"""A sparse, fixed-depth table for the restart's dense exclusion case.

The first missing nonnegative integer among m records is at most m.
A proven capacity on the record count therefore bounds the address
space even when grid values themselves are much larger. No hashing,
resampling of parameters, or assumption of distinct records is needed.
"""


class BlockedGrid:
    """Store blocked distances from the top of the parameter grid.

    The radix tree is exactly eight levels deep. Its bottom entries
    store one word of bits each. Pages that have no marks stay absent.
    The public count includes duplicates and out-of-window records.
    """

    __slots__ = ("capacity", "count", "_width", "_low", "_stride",
                 "_mask", "_root", "_page_mask")

    def __init__(self, capacity, bits):
        if capacity < 0 or bits < 1:
            raise ValueError("invalid record bound or word size")
        self.capacity = capacity
        self.count = 0
        self._low = (bits - 1).bit_length()
        self._width = 1 << self._low
        self._mask = (1 << self._width) - 1
        address_bits = (capacity >> self._low).bit_length()
        self._stride = max(1, (address_bits + 7) // 8)
        self._page_mask = (1 << self._stride) - 1
        self._root = [None] * (self._page_mask + 1)

    def _page(self, address, create):
        page = self._root
        stride, mask = self._stride, self._page_mask
        for shift in range(7*stride, 0, -stride):
            i = (address >> shift) & mask
            child = page[i]
            if child is None:
                if not create:
                    return None
                child = [None] * (mask + 1)
                page[i] = child
            page = child
        return page

    def extend(self, indices):
        for k in indices:
            if k < 0:
                raise ValueError("negative distance from top of grid")
            self.count += 1
            if self.count > self.capacity:
                raise ArithmeticError("exclusion count exceeded packing bound")
            if k > self.capacity:
                continue
            address = k >> self._low
            page = self._page(address, True)
            i = address & self._page_mask
            page[i] = (page[i] or 0) | (1 << (k & (self._width - 1)))

    def first(self):
        """First unmarked distance. Search in increasing word order."""
        for address in range(1 + (self.count >> self._low)):
            page = self._page(address, False)
            if page is None:
                return address << self._low
            word = page[address & self._page_mask] or 0
            if word != self._mask:
                lowest = (~word) & (word+1)
                return (address << self._low) + lowest.bit_length()-1
        raise ArithmeticError("no open index in a provably sufficient interval")
