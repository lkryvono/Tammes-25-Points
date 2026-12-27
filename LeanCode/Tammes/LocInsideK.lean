import Tammes.CertBoxK

/-! # A box inside another box, for the kernel (worker D)

`W.getD k 0` is the box of an exit, `X` the box at a leaf of the tree, `J` the numbers of the edges. A field has 12 bits for each end; the upper end 3072 means that there is no bound. -/

namespace Tammes.CertK

/-- the field `j` of `X` lies inside the field `j` of `W` -/
def inJ (X W j : Nat) : Bool :=
  (fun x w => (fun hx hw => and (Nat.ble (Nat.mod w 4096) (Nat.mod x 4096)) (or (Nat.beq hw 3072) (and (Nat.ble hx hw) (Nat.blt hx 3072)))) (Nat.div x 4096) (Nat.div w 4096)) (fld X j) (fld W j)
def inBox (J : List Nat) (X W : Nat) : Bool := J.all fun j => inJ X W j
/-- every box of the list lies in the box with the number `k` of `Ws` -/
def inAll (J Ws : List Nat) : List Nat → List Nat → Bool
  | [], _ => true
  | X :: Xs, k :: ks => and (inBox J X (Ws.getD k 0)) (inAll J Ws Xs ks)
  | _ :: _, [] => false

end Tammes.CertK
