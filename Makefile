CC      ?= gcc
CFLAGS  ?= -O3 -march=native -std=c99 -Wall -Wextra -Isrc
LDFLAGS ?= -lm

ifeq ($(OS),Windows_NT)
  EXE := .exe
  DLEXT := dll
  SHFLAGS := -shared
  # GCC 13 on Win64 can emit aligned 256-bit stores to 16-byte stack
  # slots for aggregate copies. Limit copy width, keeping FMA enabled.
  ifneq ($(filter 13.%,$(shell $(CC) -dumpfullversion -dumpversion)),)
    COPYFLAGS := -mmove-max=128 -mstore-max=128
  endif
  MKDIR_BUILD := if not exist build mkdir build
  RM_BUILD := if exist build rmdir /s /q build
else
  EXE :=
  UNAME_S := $(shell uname -s)
  ifeq ($(UNAME_S),Darwin)
    DLEXT := dylib
    SHFLAGS := -dynamiclib -fPIC
  else
    DLEXT := so
    SHFLAGS := -shared -fPIC
  endif
  MKDIR_BUILD := mkdir -p build
  RM_BUILD := rm -rf build
endif

LIB_HEADERS := $(wildcard src/*.h)
LIB_SRCS := src/polyroots.c src/lift.c src/power.c src/tropical_split.c src/fast_ea_fmm.c src/ms_amvw.c src/amvw_baseline.c src/compensated.c
LIB_OUT  := build/libpolyroots.$(DLEXT)
BENCH    := build/bench_scaling$(EXE)

TESTS := \
	build/test_baseline$(EXE) \
	build/test_tropical$(EXE) \
	build/test_fast_ea$(EXE) \
	build/test_ms_amvw$(EXE) \
	build/test_cover_multiring$(EXE) \
	build/test_recovery$(EXE) \
	build/test_proposal$(EXE)

.PHONY: all lib packed solver-control tests bench test test-packed lean audit-lean clean

all: lib tests bench

lib: $(LIB_OUT)

$(LIB_OUT): $(LIB_SRCS) $(LIB_HEADERS) Makefile
	$(MKDIR_BUILD)
	$(CC) $(CFLAGS) $(COPYFLAGS) $(SHFLAGS) -o $@ $(LIB_SRCS) $(LDFLAGS)

# Optional fixed-budget coefficient check. The solver itself does not link GMP.
GMP_FLAGS ?= -lgmp
packed: build/libpolyroots_check.$(DLEXT) uniform

solver-control: packed build/solver_norejection.$(DLEXT) build/solver_tree_only.$(DLEXT) build/solver_direct_wide.$(DLEXT) build/solver_no_mirror.$(DLEXT)

PACKED_SRCS := src/packed_check.c src/checked.c src/separated.c src/integer_disks.c src/forward_polish.c $(LIB_SRCS)
build/libpolyroots_check.$(DLEXT): $(PACKED_SRCS) $(LIB_HEADERS) Makefile
	$(MKDIR_BUILD)
	$(CC) $(CFLAGS) $(COPYFLAGS) $(SHFLAGS) -o $@ $(PACKED_SRCS) $(GMP_FLAGS) $(LDFLAGS)

# Complete Python-facing build, including the optional structure and
# all-scales accelerators. The base solver needs only lib and packed.
.PHONY: solver rows power-trial micro-trial dual-trial sweep-trial select-native
solver: lib packed unit-grid rows power-trial micro-trial dual-trial sweep-trial select-native

SELECT_SRCS := benchmarks/select_native.c benchmarks/select_graded.c benchmarks/sweep_trial.c benchmarks/sweep_power.c benchmarks/unit_grid.c $(filter-out src/checked.c src/fast_ea_fmm.c src/power.c,$(PACKED_SRCS))
SELECT_DEPS := $(wildcard benchmarks/select_lattice*.h) benchmarks/select_native.h benchmarks/select_regular.h benchmarks/micro_trial.c benchmarks/select_residual.h benchmarks/select_scale.h benchmarks/select_radial.h benchmarks/select_half.h benchmarks/select_lift.h benchmarks/select_edges.h benchmarks/dual_ring.c $(wildcard benchmarks/sweep*.h) $(wildcard benchmarks/micro*.h) src/checked.c src/fast_ea_fmm.c src/power.c $(LIB_HEADERS)
select-native: build/solver_select.$(DLEXT)

.PHONY: test-select
test-select: select-native build/test_lattice$(EXE) build/test_sweep$(EXE)
	./build/test_lattice$(EXE)
	./build/test_sweep$(EXE)

build/test_sweep$(EXE): tests/test_sweep.c benchmarks/sweep_trial.c benchmarks/sweep_power.c $(wildcard benchmarks/sweep*.h) src/power.c src/compensated.c src/fast_ea_fmm.c $(LIB_HEADERS) Makefile
	@$(MKDIR_BUILD)
	$(CC) $(CFLAGS) $(COPYFLAGS) -Ibenchmarks -o $@ $< benchmarks/sweep_power.c src/compensated.c $(LDFLAGS)

build/test_lattice$(EXE): tests/test_lattice.c $(SELECT_SRCS) $(SELECT_DEPS) Makefile
	@$(MKDIR_BUILD)
	$(CC) $(CFLAGS) $(COPYFLAGS) -Ibenchmarks -o $@ $< $(filter-out benchmarks/select_native.c,$(SELECT_SRCS)) $(GMP_FLAGS) $(LDFLAGS)

build/solver_select.$(DLEXT): $(SELECT_SRCS) $(SELECT_DEPS) Makefile
	@$(MKDIR_BUILD)
	$(CC) $(CFLAGS) $(COPYFLAGS) $(SHFLAGS) -o $@ $(SELECT_SRCS) $(GMP_FLAGS) $(LDFLAGS)

sweep-trial: build/solver_sweep.$(DLEXT)

build/solver_sweep.$(DLEXT): benchmarks/sweep_trial.c benchmarks/sweep_power.c $(wildcard benchmarks/sweep*.h) src/power.c src/compensated.c src/fast_ea_fmm.c $(LIB_HEADERS) Makefile
	@$(MKDIR_BUILD)
	$(CC) $(CFLAGS) $(COPYFLAGS) $(SHFLAGS) -o $@ $< benchmarks/sweep_power.c src/compensated.c $(LDFLAGS)

rows: build/solver_rows.$(DLEXT)
dual-trial: build/solver_dual.$(DLEXT)

build/solver_dual.$(DLEXT): benchmarks/dual_ring.c $(PACKED_SRCS) $(LIB_HEADERS) Makefile
	@$(MKDIR_BUILD)
	$(CC) $(CFLAGS) $(COPYFLAGS) $(SHFLAGS) -o $@ $< $(filter-out src/checked.c,$(PACKED_SRCS)) $(GMP_FLAGS) $(LDFLAGS)

power-trial: build/solver_power.$(DLEXT)

build/solver_rows.$(DLEXT): benchmarks/row_bounds.c $(PACKED_SRCS) $(LIB_HEADERS) Makefile
	@$(MKDIR_BUILD)
	$(CC) $(CFLAGS) $(COPYFLAGS) $(SHFLAGS) -o $@ $< $(filter-out src/checked.c,$(PACKED_SRCS)) $(GMP_FLAGS) $(LDFLAGS)

build/solver_power.$(DLEXT): benchmarks/power_trial.c benchmarks/packet_refine.h benchmarks/triple_trial.h src/power.c src/compensated.c src/fast_ea_fmm.c $(LIB_HEADERS) Makefile
	@$(MKDIR_BUILD)
	$(CC) $(CFLAGS) $(COPYFLAGS) $(SHFLAGS) -o $@ $< src/power.c src/compensated.c $(LDFLAGS)

micro-trial: build/solver_micro.$(DLEXT)

build/solver_micro.$(DLEXT): benchmarks/micro_trial.c benchmarks/micro_product.h benchmarks/micro_jet.h benchmarks/micro_short.h benchmarks/micro_groups.h $(PACKED_SRCS) $(LIB_HEADERS) Makefile
	@$(MKDIR_BUILD)
	$(CC) $(CFLAGS) $(COPYFLAGS) $(SHFLAGS) -o $@ $< $(PACKED_SRCS) $(GMP_FLAGS) $(LDFLAGS)

.PHONY: unit-grid
unit-grid: build/solver_grid.$(DLEXT)

build/solver_grid.$(DLEXT): benchmarks/unit_grid.c Makefile
	@$(MKDIR_BUILD)
	$(CC) $(CFLAGS) $(SHFLAGS) -o $@ $< $(LDFLAGS)

.PHONY: uniform
uniform: build/solver_uniform.$(DLEXT)

build/solver_uniform.$(DLEXT): benchmarks/uniform_factor.c Makefile
	@$(MKDIR_BUILD)
	$(CC) $(CFLAGS) $(SHFLAGS) -o $@ $< $(LDFLAGS)

# Post-confirmation experiment. Only change which proposal is attempted first.
.PHONY: unit-first
unit-first: build/solver_unit.$(DLEXT)

build/forward_base.o: src/forward_polish.c $(LIB_HEADERS) Makefile
	$(MKDIR_BUILD)
	$(CC) $(CFLAGS) $(COPYFLAGS) $(filter -fPIC,$(SHFLAGS)) -Dpolyroots_try_forward=polyroots_original_forward -c -o $@ $<

build/solver_unit.$(DLEXT): benchmarks/unit_first.c build/forward_base.o $(PACKED_SRCS) $(LIB_HEADERS) Makefile
	$(CC) $(CFLAGS) $(COPYFLAGS) $(SHFLAGS) -o $@ $< build/forward_base.o $(filter-out src/forward_polish.c,$(PACKED_SRCS)) $(GMP_FLAGS) $(LDFLAGS)

build/solver_norejection.$(DLEXT): $(PACKED_SRCS) $(LIB_HEADERS) Makefile
	$(MKDIR_BUILD)
	$(CC) $(CFLAGS) $(COPYFLAGS) $(SHFLAGS) -DPOLYROOTS_NO_ARC_REJECTION -o $@ $(PACKED_SRCS) $(GMP_FLAGS) $(LDFLAGS)

build/solver_tree_only.$(DLEXT): $(PACKED_SRCS) $(LIB_HEADERS) Makefile
	$(MKDIR_BUILD)
	$(CC) $(CFLAGS) $(COPYFLAGS) $(SHFLAGS) -DPOLYROOTS_NO_ARC_EXTENSIONS -o $@ $(PACKED_SRCS) $(GMP_FLAGS) $(LDFLAGS)

build/solver_direct_wide.$(DLEXT): $(PACKED_SRCS) $(LIB_HEADERS) Makefile
	$(MKDIR_BUILD)
	$(CC) $(CFLAGS) $(COPYFLAGS) $(SHFLAGS) -DPOLYROOTS_DIRECT_WIDE -o $@ $(PACKED_SRCS) $(GMP_FLAGS) $(LDFLAGS)

build/solver_no_mirror.$(DLEXT): $(PACKED_SRCS) $(LIB_HEADERS) Makefile
	$(MKDIR_BUILD)
	$(CC) $(CFLAGS) $(COPYFLAGS) $(SHFLAGS) -DPOLYROOTS_NO_MIRROR -o $@ $(PACKED_SRCS) $(GMP_FLAGS) $(LDFLAGS)

build/test_packed$(EXE): tests/test_packed.c $(PACKED_SRCS) $(LIB_HEADERS) Makefile
	$(MKDIR_BUILD)
	$(CC) $(CFLAGS) $(COPYFLAGS) -o $@ $< $(PACKED_SRCS) $(GMP_FLAGS) $(LDFLAGS)

build/test_accelerated$(EXE): tests/test_accelerated.c tests/dyadic_wide_exact.h tests/dyadic_band_exact.h $(PACKED_SRCS) $(LIB_HEADERS) Makefile
	$(MKDIR_BUILD)
	$(CC) $(CFLAGS) $(COPYFLAGS) -o $@ $< $(filter-out src/checked.c,$(PACKED_SRCS)) $(GMP_FLAGS) $(LDFLAGS)

build/test_integer$(EXE): tests/test_integer.c src/integer_disks.c $(LIB_HEADERS) Makefile
	$(MKDIR_BUILD)
	$(CC) $(CFLAGS) $(COPYFLAGS) -o $@ $< $(GMP_FLAGS) $(LDFLAGS)

test-packed: packed build/test_packed$(EXE) build/test_accelerated$(EXE) build/test_integer$(EXE)
	./build/test_packed$(EXE)
	./build/test_accelerated$(EXE)
	./build/test_integer$(EXE)

tests: $(TESTS)

build/test_proposal$(EXE): tests/test_proposal.c src/fast_ea_fmm.c src/compensated.c $(LIB_HEADERS) Makefile
	$(MKDIR_BUILD)
	$(CC) $(CFLAGS) $(COPYFLAGS) -o $@ $< src/compensated.c $(LDFLAGS)

build/test_%$(EXE): tests/test_%.c $(LIB_SRCS) $(LIB_HEADERS) Makefile
	$(MKDIR_BUILD)
	$(CC) $(CFLAGS) $(COPYFLAGS) -o $@ $< $(LIB_SRCS) $(LDFLAGS)

bench: $(BENCH)

$(BENCH): benchmarks/bench_scaling.c $(LIB_SRCS) $(LIB_HEADERS) Makefile
	$(MKDIR_BUILD)
	$(CC) $(CFLAGS) $(COPYFLAGS) -o $@ $< $(LIB_SRCS) $(LDFLAGS)

test: tests
	./build/test_baseline$(EXE)
	./build/test_tropical$(EXE)
	./build/test_fast_ea$(EXE)
	./build/test_ms_amvw$(EXE)
	./build/test_cover_multiring$(EXE)
	./build/test_recovery$(EXE)
	./build/test_proposal$(EXE)

lean:
	cd lean && lake build CertifiedRoots

audit-lean: lean
	cd lean && lake env lean Audit.lean

clean:
	$(RM_BUILD)
