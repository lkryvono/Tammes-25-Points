import Tammes.LocFrame7

/-! # Leaves of the box chains that are impossible because an edge of the hull is flipped (worker D)

Two triangulations can differ by a flat quadrangle only. Then a box around the best configuration in the labels of the other triangulation is not empty for the angles; the convexity of
the hull excludes it. If `a b c` and `b a d` are tiles of the hull and `⟪a,c⟫ + ⟪b,c⟫ > 1 + ⟪a,b⟫`, `⟪a,d⟫ + ⟪b,d⟫ > 1 + ⟪a,b⟫`, then the points `c` and `d` are both above the edge
`a b`, seen from the centre in the direction of its middle: `flat_out`. -/

noncomputable section
namespace Tammes.Loc.K
open Real
open scoped RealInnerProductSpace

variable {N : ℕ} {c0 c1 : ℝ} {t : List (Triple N)}

/-- the plane through the three points supports the hull and does not pass the centre -/
def Sup (Z : Fin N → V) (a b c : Fin N) : Prop := ∃ (n : V) (r : ℝ), 0 < r ∧ ⟪n, Z a⟫ = r ∧ ⟪n, Z b⟫ = r ∧ ⟪n, Z c⟫ = r ∧ ∀ k, ⟪n, Z k⟫ ≤ r

theorem Sup.rot {Z : Fin N → V} {a b c : Fin N} (h : Sup Z a b c) : Sup Z b c a := by
  obtain ⟨n, r, r0, h1, h2, h3, h4⟩ := h
  exact ⟨n, r, r0, h2, h3, h1, h4⟩

theorem flat_out {Z : Fin N → V} (u : ∀ i, ‖Z i‖ = 1) {s : ℝ} {a b c d : Fin N} (o1 : 0 < s * det3 (Z a) (Z b) (Z c)) (o2 : 0 < s * det3 (Z b) (Z a) (Z d)) (S : Sup Z a b c)
    (h1 : 1 + ⟪Z a, Z b⟫ < ⟪Z a, Z c⟫ + ⟪Z b, Z c⟫) (h2 : 1 + ⟪Z a, Z b⟫ < ⟪Z a, Z d⟫ + ⟪Z b, Z d⟫) : False := by
  obtain ⟨n, r, r0, na, nb, nc, le⟩ := S
  have key (v : V) : (s * det3 (Z b) (Z a) (Z d)) * ⟪v, Z c⟫ + (s * det3 (Z a) (Z b) (Z c)) * ⟪v, Z d⟫ =
      (s * det3 (Z b) (Z c) (Z d)) * ⟪v, Z a⟫ - (s * det3 (Z a) (Z c) (Z d)) * ⟪v, Z b⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, det3]
    ring
  set p := s * det3 (Z a) (Z b) (Z c)
  set q := s * det3 (Z b) (Z a) (Z d)
  set x := s * det3 (Z b) (Z c) (Z d)
  set y := s * det3 (Z a) (Z c) (Z d)
  have k1 := key n
  have k2 := key (Z a)
  have k3 := key (Z b)
  rw [na, nb, nc] at k1
  rw [real_inner_self_eq_norm_sq, u] at k2 k3
  rw [real_inner_comm (Z a) (Z b)] at k3
  set g := ⟪Z a, Z b⟫
  have g1 : -1 ≤ g := by
    have := (abs_le.mp (abs_real_inner_le_norm (Z a) (Z b))).1
    rw [u, u] at this; linarith
  have ld := le d
  have e1 : (x - y) * r ≤ (p + q) * r := by nlinarith
  have e2 : x - y ≤ p + q := le_of_mul_le_mul_right e1 r0
  have e3 : (p + q) * (1 + g) < (x - y) * (1 + g) := by nlinarith
  nlinarith

theorem enter_sup (c00 : 0 ≤ c0) {E : List (Fin N × Fin N)} {M : List (Triple N)} {cn cd ch cd' : ℤ} {T : List (List Int)} {ρ : Fin N → Fin N} {B : ℕ} {start : List Iv}
    (hc : c0 = (cn : ℝ) / cd) (hc' : c1 = (ch : ℝ) / cd') (h : enter t E M cn cd ch cd' T ρ B start = true) {X Y : Fin N → V} (hX : ∀ i, ‖X i‖ = 1) (hT : NearT T X) {σ : Equiv.Perm (Fin N)}
    (s : Sep c1 Y) (k : CertK.Rz c0 t B Y σ) : ∃ τ : Equiv.Perm (Fin N), Rt (ex X) (ex (Y ∘ τ)) (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) start ∧
      (∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ f ∈ M, 0 < s * det3 ((Y ∘ τ) f.1) ((Y ∘ τ) f.2.1) ((Y ∘ τ) f.2.2)) ∧ ∀ f ∈ M, Sup (Y ∘ τ) f.1 f.2.1 f.2.2 := by
  unfold enter at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, len⟩, h4⟩ := h
  obtain ⟨hd, hn, hd'⟩ := of_decide_eq_true h1
  have inj : Function.Injective ρ := of_decide_eq_true h2
  have len := of_decide_eq_true len
  obtain ⟨A, R, g, r, m, S, I⟩ := k
  refine ⟨(Equiv.ofBijective ρ (Finite.injective_iff_bijective.mp inj)).trans σ, ?_, ?_, ?_⟩
  · unfold Rt
    rw [List.forall₂_map_left_iff]
    refine List.forall₂_iff_zip.mpr ⟨len, fun {e d} he => ?_⟩
    obtain ⟨⟨⟨a, b⟩, b'⟩, ne⟩ := h4 _ he
    have := CertK.sideB_in I a
    rw [hc] at this
    have g := gr_sound hT hX e.1 e.2
    have q : (⟪Y (σ (ρ e.1)), Y (σ (ρ e.2))⟫ - ⟪X e.1, X e.2⟫) * u ≤ d.hi := by
      rcases b' with b' | b'
      · refine startCap_sound hd' b' ?_ g
        rw [← hc']
        exact s.2 _ _ fun e => of_decide_eq_true ne (inj (σ.injective e))
      · exact startHi_sound hd hn b' this g
    unfold Loc.K.del ip
    rw [ex_val, ex_val, ex_val, ex_val]
    exact ⟨startLo_sound hd hn b this g, q⟩
  · obtain ⟨e, he, o⟩ := m.ori
    rcases h3 with h3 | h3
    · refine ⟨e, he, fun f hf => ?_⟩
      have k := CertK.rotB_tri S (h3 f hf)
      have := o _ _ k.xu
      rw [k.a.next] at this; exact this
    · refine ⟨-e, by rcases he with rfl | rfl <;> norm_num, fun f hf => ?_⟩
      have k := CertK.rotB_tri S (h3 f hf)
      have := o _ _ k.xu
      rw [k.a.next] at this
      show 0 < -e * det3 (Y (σ (ρ f.1))) (Y (σ (ρ f.2.1))) (Y (σ (ρ f.2.2)))
      have q : det3 (Y (σ (ρ f.1))) (Y (σ (ρ f.2.1))) (Y (σ (ρ f.2.2))) = - det3 (Y (σ (ρ f.2.1))) (Y (σ (ρ f.1))) (Y (σ (ρ f.2.2))) := by unfold det3; ring
      rw [q]; linarith
  · intro f hf
    have go {x y z : Fin N} (r : CertK.rotB t x y z = true) : Sup (Y ∘ σ) x y z := by
      have k := CertK.rotB_tri S r
      obtain ⟨n, -, h1, h2, h3, h4⟩ := m.plane _ _ k.xu
      rw [k.a.next] at h3
      exact ⟨n, _, c00.trans_lt (m.R_cos _ _ k.xu), h1, h2, h3, fun i => h4 _⟩
    rcases h3 with h3 | h3
    · obtain ⟨n, r, r0, h1, h2, h4, h5⟩ := go (h3 f hf)
      exact ⟨n, r, r0, h1, h2, h4, fun i => h5 _⟩
    · obtain ⟨n, r, r0, h1, h2, h4, h5⟩ := go (h3 f hf)
      exact ⟨n, r, r0, h2, h1, h4, fun i => h5 _⟩

/-- the point `z` is above the edge `a b`, with room for the size `p/q` of the neighbourhood -/
def above (T : List (List Int)) (p q a b z : ℕ) : Bool := decide (3 * (p : ℤ) * 10 ^ 24 < q * (gr T a z + gr T b z - gr T a b - 10 ^ 24))
theorem above_lt {T : List (List Int)} {p q a b z : ℕ} (qp : (0:ℝ) < q) (h : above T p q a b z = true) :
    3 * ((p : ℝ) / q) < (gr T a z : ℝ) / 10 ^ 24 + (gr T b z : ℝ) / 10 ^ 24 - (gr T a b : ℝ) / 10 ^ 24 - 1 := by
  have v' : 3 * (p : ℝ) * 10 ^ 24 < q * ((gr T a z : ℝ) + gr T b z - gr T a b - 10 ^ 24) := by exact_mod_cast of_decide_eq_true h
  rw [mul_div_assoc', div_lt_iff₀ qp]
  have : (0:ℝ) < 10 ^ 24 := by positivity
  nlinarith

theorem near_run {T : List (List Int)} {X Z : Fin N → V} (hX : ∀ i, ‖X i‖ = 1) (hT : NearT T X) {E E' : List (Fin N × Fin N)} {st : List Iv} {p q : ℕ} (qp : (0:ℝ) < q) {m : List Bool}
    (f : finM p q m st = true) (r : Rt (ex X) (ex Z) (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) st) (hE : marks E' E m = true) :
    ∀ e ∈ E', |⟪Z e.1, Z e.2⟫ - (gr T e.1 e.2 : ℝ) / 10 ^ 24| ≤ (p : ℝ) / q := by
  intro e he
  simp only [marks, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at hE
  obtain ⟨len, hE⟩ := hE
  obtain ⟨x, hx, rfl⟩ := hE e he
  unfold Rt at r
  rw [List.forall₂_map_left_iff] at r
  obtain ⟨n, hn, hh⟩ := List.getElem_of_mem hx
  rw [List.length_zip] at hn
  rw [List.getElem_zip, Prod.mk.injEq] at hh
  obtain ⟨rfl, hm⟩ := hh
  have n1 : n < E.length := by omega
  have hn' : n < st.length := by rw [← r.length_eq]; exact n1
  have w := (List.forall₂_iff_get.mp r).2 n n1 hn'
  have b := finM_sound f n (by omega) hn' hm
  simp only [List.get_eq_getElem] at w
  unfold In Loc.K.del ip at w
  rw [ex_val, ex_val, ex_val, ex_val] at w
  exact fin_arith qp b.1 b.2 w.1 w.2 (gr_sound hT hX E[n].1 E[n].2)

/-- the triple is in the list, up to rotation -/
def hasF (M : List (Triple N)) (x y z : Fin N) : Bool := M.any fun f => decide (f = (x, y, z)) || decide (f = (y, z, x)) || decide (f = (z, x, y))
/-- the pair is in the list, in one of the two orders; the table is symmetric there -/
def hasP (T : List (List Int)) (E : List (Fin N × Fin N)) (x y : Fin N) : Bool := (E.elem (x, y) || E.elem (y, x)) && decide (gr T x y = gr T y x)

theorem hasP_near {T : List (List Int)} {Z : Fin N → V} {E : List (Fin N × Fin N)} {d : ℝ} (near : ∀ e ∈ E, |⟪Z e.1, Z e.2⟫ - (gr T e.1 e.2 : ℝ) / 10 ^ 24| ≤ d) {x y : Fin N}
    (h : hasP T E x y = true) : |⟪Z x, Z y⟫ - (gr T x y : ℝ) / 10 ^ 24| ≤ d := by
  unfold hasP at h
  rw [Bool.and_eq_true, Bool.or_eq_true, List.elem_iff, List.elem_iff, decide_eq_true_eq] at h
  obtain ⟨h | h, e⟩ := h
  · exact near _ h
  · have := near _ h
    rw [real_inner_comm, e]; exact this

theorem hasF_sup {M : List (Triple N)} {Z : Fin N → V} {e : ℝ} (o : ∀ f ∈ M, 0 < e * det3 (Z f.1) (Z f.2.1) (Z f.2.2)) (sup : ∀ f ∈ M, Sup Z f.1 f.2.1 f.2.2) {x y z : Fin N}
    (h : hasF M x y z = true) : 0 < e * det3 (Z x) (Z y) (Z z) ∧ Sup Z x y z := by
  unfold hasF at h
  obtain ⟨f, hf, h⟩ := List.any_eq_true.mp h
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at h
  have a1 := o f hf
  have a2 := sup f hf
  rcases h with (rfl | rfl) | rfl
  · exact ⟨a1, a2⟩
  · exact ⟨by rw [← det3_rot]; exact a1, a2.rot.rot⟩
  · exact ⟨by rw [← det3_rot, ← det3_rot]; exact a1, a2.rot⟩

/-- the check for the flipped edge `a b` with the tiles `a b c`, `b a d` -/
def flipOk (T : List (List Int)) (E : List (Fin N × Fin N)) (M : List (Triple N)) (p q : ℕ) (a b c d : Fin N) : Bool :=
  hasF M a b c && hasF M b a d && hasP T E a b && (hasP T E a c && hasP T E b c && above T p q a b c) && (hasP T E a d && hasP T E b d && above T p q a b d)

theorem flip_core {T : List (List Int)} {M : List (Triple N)} {Z : Fin N → V} (u : ∀ i, ‖Z i‖ = 1) {e : ℝ} (o : ∀ f ∈ M, 0 < e * det3 (Z f.1) (Z f.2.1) (Z f.2.2))
    (sup : ∀ f ∈ M, Sup Z f.1 f.2.1 f.2.2) {E : List (Fin N × Fin N)} {p q : ℕ} (qp : (0:ℝ) < q) (near : ∀ e ∈ E, |⟪Z e.1, Z e.2⟫ - (gr T e.1 e.2 : ℝ) / 10 ^ 24| ≤ (p : ℝ) / q)
    {a b c d : Fin N} (h : flipOk T E M p q a b c d = true) : False := by
  unfold flipOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩, h6⟩, ⟨h7, h8⟩, h9⟩ := h
  have n3 := abs_le.mp (hasP_near near h3)
  have val {z : Fin N} (i : hasP T E a z = true) (j : hasP T E b z = true) (k : above T p q a b z = true) : 1 + ⟪Z a, Z b⟫ < ⟪Z a, Z z⟫ + ⟪Z b, Z z⟫ := by
    have i := abs_le.mp (hasP_near near i)
    have j := abs_le.mp (hasP_near near j)
    have k := above_lt qp k
    linarith [i.1, j.1, n3.2]
  have x := hasF_sup o sup h1
  exact flat_out u x.1 (hasF_sup o sup h2).1 x.2 (val h4 h5 h6) (val h7 h8 h9)

/-- **A box that leads to a small neighbourhood of the centre, in which an edge of the hull is flipped, is empty.** `p/q`: the size of the neighbourhood. -/
theorem Frame.Is7.flat {F : Frame} {E E' : List (Fin N × Fin N)} {M : List (Triple N)} {A : List N3} (i : F.Is7 A E M) (c00 : 0 ≤ c0) {cn cd ch cd' : ℤ} (hc : c0 = (cn : ℝ) / cd)
    (hc' : c1 = (ch : ℝ) / cd') {ρ : Fin N → Fin N} {B : ℕ} {start : List Iv} (h : enter t E M cn cd ch cd' F.T ρ B start = true) {p q : ℕ} (q0 : 0 < q) {m : List Bool}
    (g : F.Goes start (finM p q m)) (hE : marks E' E m = true) {a b c d : Fin N} (ok : flipOk F.T E' M p q a b c d = true) (Y : Fin N → V) (σ : Equiv.Perm (Fin N)) (s : Sep c1 Y) :
    ¬ CertK.Rz c0 t B Y σ := fun k => by
  obtain ⟨hN, ok', un, hE1, hM⟩ := i
  subst hN
  obtain ⟨X, hX, hT⟩ := exists_unit un
  obtain ⟨τ, a1, ⟨e, e1, o⟩, sup⟩ := enter_sup c00 hc hc' h hX hT s k
  rw [hE1] at a1
  obtain ⟨st, f, r⟩ := g hX hT (Y := Y ∘ τ) (fun i => s.1 _) hE1 hM e1 o a1
  rw [← hE1] at r
  have qp : (0:ℝ) < q := by exact_mod_cast q0
  exact flip_core (fun i => s.1 _) o sup qp (near_run hX hT qp f r hE) ok

end Tammes.Loc.K
end
#print axioms Tammes.Loc.K.Frame.Is7.flat
