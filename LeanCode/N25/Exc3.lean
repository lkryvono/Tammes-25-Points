import N25.Gate3
import N25.Oct3.Search

/-! # 25 points: one vertex of degree 3 (worker D)

The word around the greatest neighbour of the vertex of degree 3 is one of the list `roots3` (N25/Gate3.lean); the search that starts with this word (N25/Oct3/Search.lean) finds the maps of
`N25.Oct3.left`. -/

namespace N25
open Tammes Hull27

theorem sub3 : ∀ p ∈ roots3, ∃ q ∈ Oct3.roots, q.1 = p.1 ∧ ∀ x ∈ p.2, x ∈ q.2 := by decide +kernel

theorem search3 : SSearchP c0 (OneThree openTriples) Oct3.left := fun Y T R g s H p => by
  obtain ⟨Z, A, B, C, t⟩ := p
  obtain ⟨r1, r2, n, W, m, cn, u, e, x, hx, w⟩ := words3 H s t
  obtain ⟨q, hq, q1, q2⟩ := sub3 _ m
  have r := H.sphere.toRegular
  have nb (v) : T.edge Z v ↔ v = A ∨ v = B ∨ v = C := by rw [← Hull27.Atlas.mem_nbr, t.nbr]; simp
  refine Oct3.search Y T R g s H (h := C) (z := Z) (fun x u y a b c e1 e2 e3 => ?_) (r.rev ((nb C).mpr (Or.inr (Or.inr rfl)))) r1 r2 (n := q.1) (W := q.2) hq (by rw [q1]; exact cn) ⟨u, e, x, q2 x hx, w⟩
  rcases t.tile x u y e1 e2 e3 with k | k | ⟨k1, k2, k3⟩
  · exact Or.inl k
  · exact Or.inr k
  · exfalso
    have n1 := r.ne e1; have n2 := r.ne e2; have n3 := r.ne e3
    rcases (nb x).mp k1 with q | q | q <;> rcases (nb u).mp k2 with q' | q' | q' <;> rcases (nb y).mp k3 with q'' | q'' | q'' <;>
      first | exact a q | exact b q' | exact c q'' | exact n1 (q.trans q'.symm) | exact n2 (q'.trans q''.symm) | exact n3 (q''.trans q.symm)

end N25
#print axioms N25.search3
