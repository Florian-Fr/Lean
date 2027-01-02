import SphericalRips.RipsSpecSeven
import SphericalRips.RipsSevenCheck

/-!
# Seven-point stressed supports on `S²`: the combinatorial half (`SevenPattern`)

Manuscript, proof of Proposition `prop:seven`. Let `S` be a positively stressed set of seven
points on `S²` at pair bound `-a`, `1/3 < a < 1/2`, labelled by `Fin 7`. Its balancing polytope
`P(S)` is a simple three-polytope (Lemma `lem:band`); the *triangles* of its dual sphere `K` are
the complements of the vertex supports of `P(S)` (`sevenTri`). We verify the hypotheses `Hyp` of
the finite search of `RipsSevenCheck`:
* every triangle has three vertices (vertex supports are positive bases, of four points);
* an edge of a triangle lies in exactly two triangles (`not_three_verts`, `exists_exchange`:
  the edges of `P(S)` are segments);
* every vertex lies in at most five triangles (Theorem `thm:pent`, `pent_threshold_five`: a
  two-face of `P(S)` has at most five vertices);
* every point `x` has a triangle avoiding it whose neighbours avoid it: the stress row of `x`
  gives a vertex of `P(S)` formed by `x` and three tight neighbours (`exists_tight_vert`, as in
  the proof of Proposition `prop:nopentstat`), and Lemma `lem:cone`
  (`eq_of_positive_basis_exchange`) shows that this vertex has no neighbour on the facet
  `p_x = 0`; so no vertex of `K` has the forbidden property.
The search then labels `S` as the octahedron stacked on one face (Table `tab:stackedoct`), and the
zero triples give the tight pairs of the stack: `sevenPattern : SevenPattern`. With the algebraic
half `stack_of_pattern`, Proposition `prop:seven` holds unconditionally (`prop_seven_uncond`).
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips

section SevenGeom

variable {x : Fin 7 → Eu 3}

/-- The triangles of the dual sphere of `P(S)`: complements of vertex supports. -/
def sevenTri (x : Fin 7 → Eu 3) (T : Finset (Fin 7)) : Prop :=
  ∃ p, IsVert x univ p ∧ spt univ p = univ \ T

theorem sevenTri_compl {p : Fin 7 → ℝ} (hp : IsVert x univ p) :
    sevenTri x (univ \ spt univ p) :=
  ⟨p, hp, (Finset.sdiff_sdiff_eq_self (subset_univ _)).symm⟩

theorem eq_compl_spt {p : Fin 7 → ℝ} {T : Finset (Fin 7)} (h : spt univ p = univ \ T) :
    T = univ \ spt univ p := by
  rw [h, Finset.sdiff_sdiff_eq_self (subset_univ _)]

theorem card_pair_compl {a b : Fin 7} (hab : a ≠ b) :
    (univ \ {a, b} : Finset (Fin 7)).card = 3 + 2 := by
  rw [card_univ_sdiff, card_pair hab]; simp

theorem sevenTri_card {T : Finset (Fin 7)} (h : sevenTri x T) : T.card = 3 := by
  obtain ⟨p, hp, hpT⟩ := h
  have h4 := hp.2
  rw [hpT, card_univ_sdiff] at h4
  simp only [Fintype.card_fin] at h4
  have := card_le_univ T
  simp only [Fintype.card_fin] at this
  omega

variable (hN : NoSmall x univ)
include hN

theorem sevenTri_le_two (a b : Fin 7) (hab : a ≠ b) (T₁ T₂ T₃ : Finset (Fin 7))
    (h₁ : sevenTri x T₁) (h₂ : sevenTri x T₂) (h₃ : sevenTri x T₃) (a₁ : a ∈ T₁) (b₁ : b ∈ T₁)
    (a₂ : a ∈ T₂) (b₂ : b ∈ T₂) (a₃ : a ∈ T₃) (b₃ : b ∈ T₃) :
    T₁ = T₂ ∨ T₁ = T₃ ∨ T₂ = T₃ := by
  obtain ⟨p₁, hp₁, e₁⟩ := h₁
  obtain ⟨p₂, hp₂, e₂⟩ := h₂
  obtain ⟨p₃, hp₃, e₃⟩ := h₃
  have hsub : ∀ {p : Fin 7 → ℝ} {T : Finset (Fin 7)}, spt univ p = univ \ T → a ∈ T → b ∈ T →
      spt univ p ⊆ univ \ {a, b} := by
    intro p T e ha hb v hv
    rw [e] at hv
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hv ⊢
    rintro (rfl | rfl) <;> contradiction
  by_contra hne
  push Not at hne
  have hneq : ∀ {p q : Fin 7 → ℝ} {T T' : Finset (Fin 7)}, spt univ p = univ \ T →
      spt univ q = univ \ T' → T ≠ T' → p ≠ q := by
    rintro p q T T' e e' hTT' rfl
    exact hTT' ((eq_compl_spt e).trans (eq_compl_spt e').symm)
  exact not_three_verts hN (card_pair_compl hab) hp₁ hp₂ hp₃ (hsub e₁ a₁ b₁) (hsub e₂ a₂ b₂)
    (hsub e₃ a₃ b₃) (hneq e₁ e₂ hne.1) (hneq e₁ e₃ hne.2.1) (hneq e₂ e₃ hne.2.2)

theorem sevenTri_two (T : Finset (Fin 7)) (h : sevenTri x T) (a : Fin 7) (ha : a ∈ T) (b : Fin 7)
    (hb : b ∈ T) (hab : a ≠ b) : ∃ T', sevenTri x T' ∧ a ∈ T' ∧ b ∈ T' ∧ T' ≠ T := by
  obtain ⟨p, hp, e⟩ := h
  have hpU : spt univ p ⊆ univ \ {a, b} := by
    intro v hv
    rw [e] at hv
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hv ⊢
    rintro (rfl | rfl) <;> contradiction
  obtain ⟨q, hq, hqU, hqp⟩ := exists_exchange hN hp (subset_univ _) (card_pair_compl hab) hpU
  have hnot : ∀ v ∈ ({a, b} : Finset (Fin 7)), v ∉ spt univ q := fun v hv hq' => by
    have := hqU hq'
    simp only [mem_sdiff] at this
    exact this.2 hv
  refine ⟨univ \ spt univ q, sevenTri_compl hq, ?_, ?_, fun hT => hqp ?_⟩
  · simpa using hnot a (by simp)
  · simpa using hnot b (by simp)
  · refine IsVert.eq_of_spt_eq hN hp hq ?_
    rw [e, ← hT, Finset.sdiff_sdiff_eq_self (subset_univ _)]

omit hN in
theorem sum_subtype_ne {M : Type*} [AddCommMonoid M] (v : Fin 7) (f : Fin 7 → M) (hf : f v = 0) :
    ∑ w : {w : Fin 7 // w ≠ v}, f w = ∑ w, f w := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun w => w ≠ v) f]
  have : ∑ w : {w : Fin 7 // ¬ w ≠ v}, f w = 0 :=
    Finset.sum_eq_zero fun w _ => by rw [show (w : Fin 7) = v from not_not.mp w.2, hf]
  rw [this, add_zero]

omit hN in
theorem sevenTri_deg (hx : ∀ i, ‖x i‖ = 1) {a : ℝ} (h12 : a < 1 / 2)
    (hpair : ∀ i j, i ≠ j → -a ≤ ⟪x i, x j⟫) (v : Fin 7) (f : Fin 6 → Finset (Fin 7))
    (hf : Function.Injective f) (hfv : ∀ i, sevenTri x (f i) ∧ v ∈ f i) : False := by
  choose p hp e using fun i => (hfv i).1
  have hpv : ∀ i, p i v = 0 := fun i =>
    (hp i).1.eq_zero_of_not_mem (by rw [e i]; simp [(hfv i).2])
  set ι := {w : Fin 7 // w ≠ v}
  have hcard : Fintype.card ι = 2 + 4 := by
    simp [ι, Fintype.card_subtype_compl]
  set y : ι → Eu 3 := fun w => x w
  have hy : IsUnit y := fun w => hx w
  have hband : ∀ i j : ι, i ≠ j → -1 / ((2 : ℕ) : ℝ) < ⟪y i, y j⟫ := by
    intro i j hij
    have := hpair i j (fun e => hij (Subtype.ext e))
    norm_num at this ⊢
    linarith
  set q : Fin 6 → ι → ℝ := fun i w => p i w
  have hqv : ∀ i, IsVertex y (q i) := by
    intro i
    have hb := (hp i).1
    refine ⟨⟨fun w => hb.1 w, ?_, ?_⟩, ?_⟩
    · have := hb.2.2.1
      rw [← sum_subtype_ne v (p i) (hpv i)] at this
      exact this
    · have := hb.2.2.2
      rw [← sum_subtype_ne v (fun w => p i w • x w) (by simp [hpv i])] at this
      exact this
    · have h3 : ((f i).erase v).card = 2 := by
        rw [card_erase_of_mem (hfv i).2, sevenTri_card (hfv i).1]
      obtain ⟨b, c, hbc, hbcE⟩ := card_eq_two.mp h3
      have hb' : b ∈ (f i).erase v := by rw [hbcE]; simp
      have hc' : c ∈ (f i).erase v := by rw [hbcE]; simp
      have hz : ∀ w ∈ (f i).erase v, p i w = 0 := fun w hw =>
        (hp i).1.eq_zero_of_not_mem (by rw [e i]; simp [(mem_erase.mp hw).2])
      exact ⟨⟨b, (mem_erase.mp hb').1⟩, ⟨c, (mem_erase.mp hc').1⟩,
        fun h => hbc (congrArg Subtype.val h), hz b hb', hz c hc'⟩
  have hqinj : Function.Injective q := by
    intro i j hij
    have hpij : p i = p j := by
      funext w
      by_cases hw : w = v
      · rw [hw, hpv, hpv]
      · exact congrFun hij ⟨w, hw⟩
    exact hf ((eq_compl_spt (e i)).trans (by rw [hpij]; exact (eq_compl_spt (e j)).symm))
  have h5 : FiveVertices y :=
    ⟨fun k => q k.castSucc, fun a b h => Fin.castSucc_injective _ (hqinj h), fun k => hqv _⟩
  exact (pent_threshold_five (n := 2) (by norm_num) hcard y hy hband h5).1 q hqinj hqv

/-- The vertex of `P(S)` formed by a point `i` and tight neighbours of it (proof of
Proposition `prop:nopentstat`): it comes from the stress row of `i`. -/
theorem exists_tight_vert {a : ℝ} (ha : 0 < a) (W : Fin 7 → Fin 7 → ℝ)
    (hW0 : ∀ i j, 0 ≤ W i j) (hWt : ∀ i j, W i j ≠ 0 → i ≠ j ∧ ⟪x i, x j⟫ = -a)
    (heq : ∀ i, ∑ j, W i j • x j = (-a * ∑ j, W i j) • x i) (hdeg : ∀ i, 0 < ∑ j, W i j)
    (i : Fin 7) :
    ∃ p, IsVert x univ p ∧ 0 < p i ∧ ∀ j ∈ spt univ p, j ≠ i → ⟪x i, x j⟫ = -a := by
  set q : Fin 7 → ℝ := fun j =>
    (W i j + if j = i then a * ∑ l, W i l else 0) / ((1 + a) * ∑ l, W i l) with hq
  have hd := hdeg i
  have hD : 0 < (1 + a) * ∑ l, W i l := by positivity
  have hWii : W i i = 0 := by by_contra h; exact (hWt i i h).1 rfl
  have hqbal : IsBal x univ q := by
    refine ⟨fun j => div_nonneg (add_nonneg (hW0 i j) (by split_ifs <;> positivity)) hD.le,
      fun j hj => absurd (mem_univ j) hj, ?_, ?_⟩
    · simp only [hq, ← sum_div, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
      rw [div_eq_one_iff_eq hD.ne']; ring
    · simp only [hq, div_eq_inv_mul, ← smul_smul, ← smul_sum, add_smul, sum_add_distrib,
        ite_smul, zero_smul, sum_ite_eq', mem_univ, ↓reduceIte, heq i]
      rw [← add_smul]; simp
  have hqi : 0 < q i := by
    simp only [hq, ↓reduceIte, hWii, zero_add]
    positivity
  obtain ⟨p, hp, hpq, hpi⟩ := exists_vert_pos hN hqbal hqi
  refine ⟨p, hp, hpi, fun j hj hji => ?_⟩
  have hqj := (mem_spt.mp (hpq hj)).2
  have hW : W i j ≠ 0 := fun h0 => hqj (by simp [hq, h0, hji])
  exact (hWt i j hW).2

omit hN in
/-- **No vertex of the dual sphere has the forbidden property** (Lemma `lem:cone`), with the
tight pairs read off from the vertex formed by `i` and its tight neighbours. -/
theorem sevenTri_cone (hx : ∀ i, ‖x i‖ = 1) (hinj : Function.Injective x) {a : ℝ}
    (hpair : ∀ i j, i ≠ j → -a ≤ ⟪x i, x j⟫) (i : Fin 7) {p : Fin 7 → ℝ}
    (hp : IsVert x univ p) (hpi : 0 < p i) (ht : ∀ j ∈ spt univ p, j ≠ i → ⟪x i, x j⟫ = -a) :
    SevenComb.InA (sevenTri x) i (univ \ spt univ p) := by
  have hi : i ∈ spt univ p := hp.1.mem_spt_iff.mpr hpi
  refine ⟨sevenTri_compl hp, by simp [hi], fun j hj ⟨z, hz, ez⟩ => ?_⟩
  have hjp : j ∉ spt univ p := by simpa using hj
  have hji : j ≠ i := fun h => hjp (h ▸ hi)
  set Y := (spt univ p).erase i with hY
  have hjY : j ∉ Y := fun h => hjp (mem_of_mem_erase h)
  have hzsub : spt univ z ⊆ insert j Y := by
    intro y hy
    rw [ez] at hy
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_erase, not_or, not_and,
      not_not] at hy
    simp only [mem_insert, hY, mem_erase]
    by_cases hyj : y = j
    · exact Or.inl hyj
    · exact Or.inr ⟨hy.1, hy.2 hyj⟩
  have hjz : j ∈ spt univ z := by
    rw [ez]; simp [hji]
  have hdep : ∑ y ∈ Y, z y • x y + z j • x j = 0 := by
    rw [← hz.1.2.2.2, add_comm, ← sum_insert (f := fun y => z y • x y) hjY]
    exact sum_subset (subset_univ _) fun y _ hy => by
      rw [hz.1.eq_zero_of_not_mem (fun h => hy (hzsub h)), zero_smul]
  have htY : ∀ y ∈ Y, ⟪x y, x i⟫ = -a := fun y hy => by
    rw [real_inner_comm]; exact ht y (mem_of_mem_erase hy) (ne_of_mem_erase hy)
  have hcY : ∀ y ∈ Y, -a ≤ ⟪x y, x j⟫ := fun y hy =>
    hpair y j (fun h => hjY (h ▸ hy))
  have := eq_of_positive_basis_exchange Y x (x i) (x j) (hx i) (hx j) a htY hcY z
    (fun y _ => hz.1.1 y) (z j) (hz.1.pos_of_mem hjz) hdep
  exact hji (hinj this)

end SevenGeom

/-- **`SevenPattern` holds** (the combinatorial half of Proposition `prop:seven`): every
positively stressed set of seven points on `S²` at pair bound `-a`, `1/3 < a < 1/2`, has labels
`z, u₁, u₂, u₃, v₁, v₂, v₃` with the tight pairs `⟪z, vᵢ⟫ = ⟪uᵢ, uⱼ⟫ = ⟪vᵢ, uⱼ⟫ = -a`, `i ≠ j`. -/
theorem sevenPattern : SevenPattern := by
  intro S a h13 h12 hS h7
  obtain ⟨-, hunit, hpairS, W, hW0, hWt, hWeq, hWdeg, -⟩ := hS
  set e0 : Fin 7 ≃ S := (S.equivFin.trans (finCongr h7)).symm
  set x : Fin 7 → Eu 3 := fun i => (e0 i : Eu 3) with hxdef
  have hx : ∀ i, ‖x i‖ = 1 := fun i => hunit _ (e0 i).2
  have hinj : Function.Injective x := fun i j h => e0.injective (Subtype.ext h)
  have hpair : ∀ i j, i ≠ j → -a ≤ ⟪x i, x j⟫ := fun i j hij =>
    hpairS _ (e0 i).2 _ (e0 j).2 fun h => hij (hinj h)
  have hN : NoSmall x univ := noSmall_of_pairBound (fun i _ => hx i) (by linarith)
    (by norm_num; linarith) fun i _ j _ hij => hpair i j hij
  have hsum : ∀ {M : Type} [AddCommMonoid M] (g : Eu 3 → M), ∑ j, g (x j) = ∑ u ∈ S, g u := by
    intro M _ g
    rw [← Finset.sum_coe_sort S g]
    exact Equiv.sum_comp e0 (fun u : S => g u)
  set Wl : Fin 7 → Fin 7 → ℝ := fun i j => W (x i) (x j)
  have hWt' : ∀ i j, Wl i j ≠ 0 → i ≠ j ∧ ⟪x i, x j⟫ = -a := fun i j h => by
    obtain ⟨-, hne, ht⟩ := hWt _ _ h
    exact ⟨fun e => hne (by rw [e]), ht⟩
  have heq : ∀ i, ∑ j, Wl i j • x j = (-a * ∑ j, Wl i j) • x i := fun i => by
    rw [hsum (fun u => W (x i) u • u), hsum (fun u => W (x i) u)]
    exact hWeq _ (e0 i).2
  have hdeg : ∀ i, 0 < ∑ j, Wl i j := fun i => by
    rw [hsum (fun u => W (x i) u)]; exact hWdeg _ (e0 i).2
  have htv := exists_tight_vert hN (by linarith) Wl (fun i j => hW0 _ _) hWt' heq hdeg
  have hH : SevenComb.Hyp (sevenTri x) :=
    { card := fun T h => sevenTri_card h
      le_two := sevenTri_le_two hN
      two := sevenTri_two hN
      deg := sevenTri_deg hx h12 hpair
      cone := fun i => by
        obtain ⟨p, hp, hpi, ht⟩ := htv i
        exact ⟨_, sevenTri_cone hx hinj hpair i hp hpi ht⟩ }
  obtain ⟨L, hL, hc⟩ := SevenComb.concl_of_hyp hH
  have tight : ∀ i j, j ≠ i → (∀ T, SevenComb.InA (sevenTri x) i T → j ∉ T) →
      ⟪x i, x j⟫ = -a := by
    intro i j hji hj
    obtain ⟨p, hp, hpi, ht⟩ := htv i
    have := hj _ (sevenTri_cone hx hinj hpair i hp hpi ht)
    exact ht j (by simpa using this) hji
  have hbij : Function.Bijective L :=
    (Fintype.bijective_iff_injective_and_card L).mpr ⟨hL, by simp⟩
  refine ⟨(Equiv.ofBijective L hbij).trans e0, ?_, ?_, ?_⟩
  · intro i
    show ⟪x (L _), x (L _)⟫ = -a
    rw [real_inner_comm]
    refine tight (L (.inr (.inl i))) (L (.inr (.inr ()))) (fun h => ?_) fun T hT => ?_
    · exact absurd (hL h) (by simp)
    · exact ((hc _ T hT).2 i (i + 1) (by fin_cases i <;> decide) rfl).2
  · intro i j hij
    show ⟪x (L _), x (L _)⟫ = -a
    exact tight (L (.inl i)) (L (.inl j)) (fun h => hij (Sum.inl_injective (hL h)).symm) fun T hT =>
      (hc _ T hT).1 i j hij rfl
  · intro i j hij
    show ⟪x (L _), x (L _)⟫ = -a
    exact tight (L (.inr (.inl i))) (L (.inl j)) (fun h => absurd (hL h) (by simp)) fun T hT =>
      ((hc _ T hT).2 i j hij rfl).1

/-- **Proposition `prop:seven`** (unconditional): a positively stressed set on `S²` at
`1/3 < a < 1/2` (diameter in `(ζ₂, 2π/3)`) with at most six points is the regular pentagonal
pyramid at `a₅`; with seven points, `a = a₉` and it is congruent to the stack `Σ`. -/
theorem prop_seven_uncond {S : Finset (Eu 3)} {a : ℝ} (h13 : 1 / 3 < a) (h12 : a < 1 / 2)
    (hS : IsStressedSet S a) :
    (S.card ≤ 6 → S.card = 6 ∧ a = aP 5 ∧
      ∃ e : Option (Fin 5) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 5 i) = e i) ∧
    (S.card = 7 → a = aP 9 ∧ ∃ e : StackIdx ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
      ∀ I, L (stack I) = e I) :=
  prop_seven sevenPattern h13 h12 hS

end SphericalRips
