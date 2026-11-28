/-! Balanced tree of packed `Nat` chunks (32 entries per leaf).  No imports. -/
namespace C493

inductive Tree where
  | leaf (v : Nat)
  | node (pivot : Nat) (l r : Tree)

def Tree.chunk : Tree → Nat → Nat
  | .leaf v, _ => v
  | .node p l r, i => bif Nat.blt i p then l.chunk i else r.chunk i

/-- Entry `i` of a table whose entries are `w` bits wide. -/
def Tree.entry (t : Tree) (w i : Nat) : Nat := t.chunk i >>> (w * (i % 32))

end C493
