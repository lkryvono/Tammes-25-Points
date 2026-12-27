import Tammes.LocInsideK
import Tammes.LocBox

/-! # Boxes inside the boxes of the exits (worker D)

The check that a box leads to an exit (`enter`) is made once for every exit; the boxes at the leaves of the tree have only to lie inside. -/

noncomputable section
namespace Tammes.CertK
variable {N : ℕ} {c0 : ℝ} {t : List (Triple N)}

/-- all sides of the triangles are among the numbers `J` -/
def sidesIn (t : List (Triple N)) (J : List ℕ) : Bool := t.all fun f => J.elem (ix f.1 f.2.1) && J.elem (ix f.2.1 f.2.2) && J.elem (ix f.2.2 f.1)

theorem inJ_iff {X W j : ℕ} (h : inJ X W j = true) :
    (fld W j % 4096 ≤ fld X j % 4096) ∧ (fld W j / 4096 = 3072 ∨ (fld X j / 4096 ≤ fld W j / 4096 ∧ fld X j / 4096 < 3072)) := by
  unfold inJ at h
  generalize fld X j = x at h ⊢
  generalize fld W j = w at h ⊢
  have e1 (a b : ℕ) : Nat.mod a b = a % b := rfl
  have e2 (a b : ℕ) : Nat.div a b = a / b := rfl
  simp only [e1, e2, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq] at h
  exact h

theorem inJ_sound {X W j : ℕ} (h : inJ X W j = true) {x : ℝ} (k : InF (fld X j) x) : InF (fld W j) x := by
  have h := inJ_iff h
  generalize fld X j = p at h k
  generalize fld W j = w at h ⊢
  obtain ⟨a, b⟩ := k
  refine ⟨le_trans (by exact_mod_cast h.1) a, ?_⟩
  rcases h.2 with h2 | ⟨h2, h3⟩
  · exact Or.inl h2
  · rcases b with b | b
    · omega
    · exact Or.inr (b.trans (by exact_mod_cast h2))

theorem inBox_rz {J : List ℕ} (hJ : sidesIn t J = true) {X W : ℕ} (h : inBox J X W = true) {Y : Fin N → V} {σ : Equiv.Perm (Fin N)} (k : Rz c0 t X Y σ) : Rz c0 t W Y σ := by
  obtain ⟨A, R, g, r, m, S, I⟩ := k
  refine ⟨A, R, g, r, m, S, fun f hf => ?_⟩
  have s := List.all_eq_true.mp hJ f hf
  simp only [Bool.and_eq_true, List.elem_iff] at s
  have go {j : ℕ} (hj : j ∈ J) := List.all_eq_true.mp h j hj
  obtain ⟨i1, i2, i3⟩ := I f hf
  exact ⟨inJ_sound (go s.1.1) i1, inJ_sound (go s.1.2) i2, inJ_sound (go s.2) i3⟩

/-- **What holds for the boxes of the exits holds for the boxes at the leaves.** `P` is a statement about all configurations in a box. -/
theorem inAll_sound {J : List ℕ} (hJ : sidesIn t J = true) {Ws : List ℕ} {P : (Fin N → V) → Equiv.Perm (Fin N) → Prop} (hW : ∀ W ∈ Ws, ∀ Y σ, Rz c0 t W Y σ → P Y σ) :
    ∀ (Xs ks : List ℕ), inAll J Ws Xs ks = true → (∀ k ∈ ks, k < Ws.length) → ∀ X ∈ Xs, ∀ Y σ, Rz c0 t X Y σ → P Y σ := by
  intro Xs
  induction Xs with
  | nil => intro ks _ _ X hX; exact absurd hX List.not_mem_nil
  | cons X Xs ih =>
    intro ks h hk X' hX Y σ r
    cases ks with
    | nil => rw [inAll] at h; exact absurd h Bool.false_ne_true
    | cons k ks =>
      rw [inAll, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hX with e | hX
      · rw [e] at r
        have l := hk k List.mem_cons_self
        refine hW (Ws.getD k 0) ?_ Y σ (inBox_rz hJ h.1 r)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l]
        exact List.getElem_mem l
      · exact ih ks h.2 (fun k m => hk k (List.mem_cons_of_mem _ m)) X' hX Y σ r

end Tammes.CertK
end
#print axioms Tammes.CertK.inAll_sound
