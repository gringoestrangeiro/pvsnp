import PCEdgeRes

/-!
# A vertex's color tie

`Ref v c`: the fact that vertex v's color is vertex 0's color plus c. Used by `PCCollapse` to
state and manipulate partial colorings. Unconditional -- nothing here depends on anything
unproven.
-/

namespace PCCore

open PCTight PCEdgeRes

/-- The tie "vertex v's color is vertex 0's plus c": y_v − y_0 − c, written y_v + 2·y_0 + 2·c. -/
def Ref (v : Nat) (c : Fin 3) : Expr := .add (Lin v 0) (.const (2 * c))

theorem deg_Ref (v : Nat) (c : Fin 3) : (Ref v c).deg = 1 := rfl

/-- The ties of a list of (vertex, color) pairs. -/
def refs (as : List (Nat × Fin 3)) : List Expr := as.map fun p => Ref p.1 p.2

end PCCore
