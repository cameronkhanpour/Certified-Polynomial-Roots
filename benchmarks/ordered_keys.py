"""Deterministic AVL set for the disjoint disk index.

The grid keys are user-dependent tuples of integers. Hash collisions must
not determine the worst-case cost. No deletion or iteration is needed.
"""


class _Node:
    __slots__ = "key", "left", "right", "height"

    def __init__(self, key):
        self.key = key
        self.left = self.right = None
        self.height = 1

    def update(self):
        left = self.left.height if self.left else 0
        right = self.right.height if self.right else 0
        self.height = 1 + max(left, right)
        return left - right

    def rotate_right(self):
        root = self.left
        self.left, root.right = root.right, self
        self.update()
        root.update()
        return root

    def rotate_left(self):
        root = self.right
        self.right, root.left = root.left, self
        self.update()
        root.update()
        return root


def _insert(node, key):
    if node is None:
        return _Node(key)
    if key < node.key:
        node.left = _insert(node.left, key)
    elif key > node.key:
        node.right = _insert(node.right, key)
    else:
        return node
    balance = node.update()
    if balance > 1:
        if key > node.left.key:
            node.left = node.left.rotate_left()
        return node.rotate_right()
    if balance < -1:
        if key < node.right.key:
            node.right = node.right.rotate_right()
        return node.rotate_left()
    return node


class OrderedKeys:
    def __init__(self):
        self.root = None

    def __contains__(self, key):
        node = self.root
        while node is not None:
            if key == node.key:
                return True
            node = node.left if key < node.key else node.right
        return False

    def add(self, key):
        self.root = _insert(self.root, key)
