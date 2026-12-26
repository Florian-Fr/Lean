module

public import TopComb.CohenMacaulay.Basic
public import TopComb.Polytopes.Eulerian

/-!
# Eulerian simplicial complexes and Eulerian posets

Let `K` be a finite simplicial complex that is pure of dimension `d`. The faces of `K` with the empty
face and an additional greatest element form a graded poset `TopComb.FaceNumbers.AugFacePoset K` of
rank `d + 2`.

* `TopComb.FaceNumbers.mu_coe_coe`: `μ(σ, τ) = (-1) ^ (|τ| - |σ|)` for faces `σ ⊆ τ`.
* `TopComb.FaceNumbers.mu_coe_top`: `μ(σ, ⊤) = χ(link K σ) - 1`, the reduced Euler characteristic of
  the link.
* `TopComb.FaceNumbers.isEulerianPoset_iff_isEulerianSphere`: **the poset is Eulerian if and only if
  the complex is an Eulerian sphere**, that is, `K` and the links of its faces have the Euler
  characteristics of spheres of the same dimension.

## References

* R. P. Stanley, *Enumerative Combinatorics I*, Section 3.16 (second edition).
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex

namespace TopComb.FaceNumbers

/-- A function that satisfies the recursion of the Möbius function `μ(a, ·)` is equal to it. -/
theorem mu_eq_of_forall_sum_Icc {X : Type*} [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]
    {a : X} (g : X → ℤ) (h : ∀ x, a ≤ x → ∑ y ∈ Icc a x, g y = if a = x then 1 else 0) {x : X}
    (hx : a ≤ x) : IncidenceAlgebra.mu ℤ a x = g x := by
  induction hn : #(Icc a x) using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    have h1 := (h x hx).symm.trans (Finset.sum_erase_add _ _ (right_mem_Icc.2 hx)).symm
    have h2 := (IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) a x).symm.trans
      (Finset.sum_erase_add _ _ (right_mem_Icc.2 hx)).symm
    have h3 : ∑ y ∈ (Icc a x).erase x, IncidenceAlgebra.mu ℤ a y = ∑ y ∈ (Icc a x).erase x, g y := by
      refine Finset.sum_congr rfl fun y hy => ?_
      obtain ⟨hyx, hy⟩ := mem_erase.1 hy
      obtain ⟨hay, hyx'⟩ := mem_Icc.1 hy
      refine ih _ (hn ▸ card_lt_card ⟨Icc_subset_Icc_right hyx', fun hs => hyx ?_⟩) hay rfl
      exact le_antisymm hyx' (mem_Icc.1 (hs (right_mem_Icc.2 hx))).2
    rw [h3] at h2
    linarith

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι}

variable (K) in
/-- The poset of the faces of a complex, with the empty face and an additional greatest element. -/
abbrev AugFacePoset : Type _ := WithTop (augFaces K)

/-- The grading of the poset `AugFacePoset K` of a pure complex by the number of vertices. -/
@[instance_reducible]
def augFaceGradeOrder [DecidableEq ι] {d : ℕ} (hK : K.IsPure d) (hne : K ≠ ⊥) :
    GradeOrder ℕ (AugFacePoset K) where
  grade := WithTop.recTopCoe (d + 2) fun σ => #σ.1
  grade_strictMono := by
    intro x y hxy
    induction x using WithTop.recTopCoe with
    | top => exact absurd hxy not_top_lt
    | coe σ =>
      induction y using WithTop.recTopCoe with
      | top =>
        change #σ.1 < d + 2
        rcases σ.2 with h | h
        · rw [h, card_empty]
          omega
        · have := hK.card_le h
          omega
      | coe τ =>
        have h : σ < τ := WithTop.coe_lt_coe.1 hxy
        exact card_lt_card h
  covBy_grade := by
    intro x y hxy
    refine Order.covBy_iff_add_one_eq.2 ?_
    induction x using WithTop.recTopCoe with
    | top => exact absurd hxy.lt not_top_lt
    | coe σ =>
      induction y using WithTop.recTopCoe with
      | top =>
        change #σ.1 + 1 = d + 2
        obtain ⟨ρ, hρ, hσρ⟩ : ∃ ρ ∈ K, σ.1 ⊆ ρ := by
          rcases σ.2 with h | h
          · obtain ⟨ρ, hρ⟩ := exists_mem_of_ne_bot hne
            exact ⟨ρ, hρ, h ▸ empty_subset ρ⟩
          · exact ⟨_, h, Subset.rfl⟩
        obtain ⟨τ, hτ, hρτ, hc⟩ := isPure_iff.1 hK ρ hρ
        have h : σ = ⟨τ, .inr hτ⟩ := by
          by_contra hσ
          exact hxy.2 (WithTop.coe_lt_coe.2 (lt_of_le_of_ne (b := (⟨τ, .inr hτ⟩ : augFaces K))
            (hσρ.trans hρτ) hσ)) (WithTop.coe_lt_top _)
        rw [h]
        change #τ + 1 = d + 2
        omega
      | coe τ =>
        change #σ.1 + 1 = #τ.1
        have hστ : σ < τ := WithTop.coe_lt_coe.1 hxy.lt
        have hlt : σ.1 ⊂ τ.1 := hστ
        obtain ⟨v, hv, hvσ⟩ := exists_of_ssubset hlt
        have hsub : insert v σ.1 ⊆ τ.1 := insert_subset hv hlt.1
        have h : (⟨insert v σ.1, augFaces_down _ τ.2 _ hsub⟩ : augFaces K) = τ := by
          by_contra hτ
          refine hxy.2 (c := ((⟨insert v σ.1, augFaces_down _ τ.2 _ hsub⟩ : augFaces K) :
            AugFacePoset K)) (WithTop.coe_lt_coe.2 (ssubset_insert hvσ))
            (WithTop.coe_lt_coe.2 (lt_of_le_of_ne hsub hτ))
        rw [← h, card_insert_of_notMem hvσ]

section Moebius

variable [DecidableEq ι] [LocallyFiniteOrder (AugFacePoset K)] [DecidableEq (AugFacePoset K)]

/-- The values of the Möbius function `μ(σ, ·)`. -/
private noncomputable def muValue (σ : augFaces K) : AugFacePoset K → ℤ :=
  WithTop.recTopCoe ((link K σ.1).eulerChar - 1) fun τ => (-1) ^ (#τ.1 - #σ.1)

omit [DecidableEq (AugFacePoset K)] in
private theorem sum_Icc_coe {σ τ : augFaces K} (h : σ ≤ τ) :
    ∑ y ∈ Icc (σ : AugFacePoset K) τ, muValue σ y = if σ = τ then 1 else 0 := by
  have h1 : ∑ y ∈ Icc (σ : AugFacePoset K) τ, muValue σ y =
      ∑ ρ ∈ (τ.1 \ σ.1).powerset, (-1 : ℤ) ^ #ρ := by
    refine (Finset.sum_bij (fun ρ hρ => ((⟨ρ ∪ σ.1, augFaces_down _ τ.2 _ (union_subset
      ((mem_powerset.1 hρ).trans sdiff_subset) h)⟩ : augFaces K) : AugFacePoset K)) ?_ ?_ ?_ ?_).symm
    · intro ρ hρ
      exact mem_Icc.2 ⟨WithTop.coe_le_coe.2 (show σ.1 ⊆ ρ ∪ σ.1 from subset_union_right),
        WithTop.coe_le_coe.2 (show ρ ∪ σ.1 ⊆ τ.1 from union_subset
          ((mem_powerset.1 hρ).trans sdiff_subset) h)⟩
    · intro ρ hρ ρ' hρ' e
      have e : ρ ∪ σ.1 = ρ' ∪ σ.1 := congrArg Subtype.val (WithTop.coe_injective e)
      rw [← union_sdiff_cancel_right (disjoint_sdiff_self_left.mono_left (mem_powerset.1 hρ)), e,
        union_sdiff_cancel_right (disjoint_sdiff_self_left.mono_left (mem_powerset.1 hρ'))]
    · intro y hy
      obtain ⟨hy1, hy2⟩ := mem_Icc.1 hy
      induction y using WithTop.recTopCoe with
      | top => exact absurd (top_le_iff.1 hy2) WithTop.coe_ne_top
      | coe ρ =>
        have h1 : σ ≤ ρ := WithTop.coe_le_coe.1 hy1
        have h2 : ρ ≤ τ := WithTop.coe_le_coe.1 hy2
        exact ⟨ρ.1 \ σ.1, mem_powerset.2 (sdiff_subset_sdiff h2 Subset.rfl),
          congrArg _ (Subtype.ext (sdiff_union_of_subset h1))⟩
    · intro ρ hρ
      change _ = (-1 : ℤ) ^ (#(ρ ∪ σ.1) - #σ.1)
      rw [card_union_of_disjoint (disjoint_sdiff_self_left.mono_left (mem_powerset.1 hρ)),
        Nat.add_sub_cancel]
  rw [h1, sum_powerset_neg_one_pow_card]
  refine ite_cond_congr (propext ?_)
  rw [sdiff_eq_empty_iff_subset]
  exact ⟨fun h' => le_antisymm h h', fun h' => h' ▸ le_rfl⟩

omit [DecidableEq (AugFacePoset K)] in
private theorem sum_Icc_top (hK : K.faces.Finite) (σ : augFaces K) :
    ∑ y ∈ Icc (σ : AugFacePoset K) ⊤, muValue σ y = 0 := by
  classical
  have hfin : (link K σ.1).faces.Finite := hK.subset fun τ hτ => (mem_link.1 hτ).1
  have hmem : ∀ {ρ}, ρ ∈ hfin.toFinset ↔ ρ ∈ link K σ.1 := Set.Finite.mem_toFinset hfin
  have hE : ∑ ρ ∈ insert ∅ hfin.toFinset, (-1 : ℤ) ^ #ρ = 1 - (link K σ.1).eulerChar := by
    rw [sum_insert fun h => by simpa using ((link K σ.1).isRelLowerSet_faces (hmem.1 h)).1,
      eulerChar_eq_sum_toFinset hfin, card_empty, pow_zero, sub_eq_add_neg, ← sum_neg_distrib]
    exact congrArg _ (sum_congr rfl fun ρ _ => by ring)
  have hins : ∀ {ρ}, ρ ∈ insert ∅ hfin.toFinset ↔ ρ ∈ augFaces (link K σ.1) := by
    intro ρ
    rw [mem_insert, hmem, mem_augFaces]
  have h1 : ∑ y ∈ (Icc (σ : AugFacePoset K) ⊤).erase ⊤, muValue σ y =
      ∑ ρ ∈ insert ∅ hfin.toFinset, (-1 : ℤ) ^ #ρ := by
    have hl : ∀ ρ ∈ insert ∅ hfin.toFinset, Disjoint ρ σ.1 ∧ ρ ∪ σ.1 ∈ augFaces K :=
      fun ρ hρ => (mem_augFaces_link σ.2).1 (hins.1 hρ)
    refine (Finset.sum_bij (fun ρ hρ => ((⟨ρ ∪ σ.1, (hl ρ hρ).2⟩ : augFaces K) : AugFacePoset K))
      ?_ ?_ ?_ ?_).symm
    · exact fun ρ hρ => mem_erase.2 ⟨WithTop.coe_ne_top, mem_Icc.2
        ⟨WithTop.coe_le_coe.2 (show σ.1 ⊆ ρ ∪ σ.1 from subset_union_right), le_top⟩⟩
    · intro ρ hρ ρ' hρ' e
      have e : ρ ∪ σ.1 = ρ' ∪ σ.1 := congrArg Subtype.val (WithTop.coe_injective e)
      rw [← union_sdiff_cancel_right (hl ρ hρ).1, e, union_sdiff_cancel_right (hl ρ' hρ').1]
    · intro y hy
      obtain ⟨hy0, hy⟩ := mem_erase.1 hy
      induction y using WithTop.recTopCoe with
      | top => exact absurd rfl hy0
      | coe ρ =>
        have h1 : σ ≤ ρ := WithTop.coe_le_coe.1 (mem_Icc.1 hy).1
        refine ⟨ρ.1 \ σ.1, hins.2 ((mem_augFaces_link σ.2).2 ⟨disjoint_sdiff_self_left, ?_⟩),
          congrArg _ (Subtype.ext (sdiff_union_of_subset h1))⟩
        rw [sdiff_union_of_subset h1]
        exact ρ.2
    · intro ρ hρ
      change _ = (-1 : ℤ) ^ (#(ρ ∪ σ.1) - #σ.1)
      rw [card_union_of_disjoint (hl ρ hρ).1, Nat.add_sub_cancel]
  rw [← Finset.sum_erase_add _ _ (right_mem_Icc.2 (le_top : (σ : AugFacePoset K) ≤ ⊤)), h1, hE]
  change 1 - (link K σ.1).eulerChar + ((link K σ.1).eulerChar - 1) = 0
  ring

private theorem mu_eq_muValue (hK : K.faces.Finite) {σ : augFaces K} {x : AugFacePoset K}
    (hx : (σ : AugFacePoset K) ≤ x) : IncidenceAlgebra.mu ℤ (σ : AugFacePoset K) x = muValue σ x := by
  refine mu_eq_of_forall_sum_Icc _ (fun y hy => ?_) hx
  induction y using WithTop.recTopCoe with
  | top => rw [sum_Icc_top hK, ite_eq_right WithTop.coe_ne_top]
  | coe τ =>
    rw [sum_Icc_coe (WithTop.coe_le_coe.1 hy)]
    exact ite_cond_congr (propext WithTop.coe_inj.symm)

/-- The Möbius function of the face poset of a complex on an interval between two faces. -/
theorem mu_coe_coe (hK : K.faces.Finite) {σ τ : augFaces K} (h : σ ≤ τ) :
    IncidenceAlgebra.mu ℤ (σ : AugFacePoset K) τ = (-1) ^ (#τ.1 - #σ.1) :=
  mu_eq_muValue hK (WithTop.coe_le_coe.2 h)

/-- **The Möbius function `μ(σ, ⊤)`** of the face poset of a complex is the reduced Euler
characteristic of the link of `σ`. -/
theorem mu_coe_top (hK : K.faces.Finite) (σ : augFaces K) :
    IncidenceAlgebra.mu ℤ (σ : AugFacePoset K) ⊤ = (link K σ.1).eulerChar - 1 :=
  mu_eq_muValue hK le_top

/-- **Eulerian complexes and Eulerian posets.** Let `K` be a nonempty finite complex that is pure of
dimension `d`. The poset of its faces, with the empty face and an additional greatest element, is
Eulerian if and only if `K` is an Eulerian sphere: `K` and the links of its faces `σ` have the Euler
characteristics of spheres of dimension `d` and `d - |σ|`. -/
theorem isEulerianPoset_iff_isEulerianSphere (hK : K.faces.Finite) {d : ℕ} (hp : K.IsPure d)
    (hne : K ≠ ⊥) :
    letI := augFaceGradeOrder hp hne
    IsEulerianPoset (AugFacePoset K) ↔ K.IsEulerianSphere (d + 1) := by
  let _ := augFaceGradeOrder hp hne
  have hcoe : ∀ σ : augFaces K, grade ℕ (σ : AugFacePoset K) = #σ.1 := fun _ => rfl
  have htop : grade ℕ (⊤ : AugFacePoset K) = d + 2 := rfl
  have hcard : ∀ σ ∈ augFaces K, #σ ≤ d + 1 := by
    rintro σ (rfl | h)
    · simp
    · exact hp.card_le h
  have hkey : ∀ σ ∈ augFaces K, ((link K σ).eulerChar - 1 = (-1) ^ (d + 2 - #σ) ↔
      1 - (link K σ).eulerChar = (-1) ^ (d + 1 - #σ)) := by
    intro σ hσ
    have := hcard σ hσ
    rw [show d + 2 - #σ = d + 1 - #σ + 1 by omega, pow_succ]
    constructor <;> intro h <;> linarith
  have h1 : IsEulerianPoset (AugFacePoset K) ↔
      ∀ σ ∈ augFaces K, 1 - (link K σ).eulerChar = (-1) ^ (d + 1 - #σ) := by
    constructor
    · intro h σ hσ
      have := h ((⟨σ, hσ⟩ : augFaces K) : AugFacePoset K) ⊤ le_top
      rw [mu_coe_top hK, hcoe, htop] at this
      exact (hkey σ hσ).1 this
    · intro h x y hxy
      induction x using WithTop.recTopCoe with
      | top => rw [top_le_iff.1 hxy, IncidenceAlgebra.mu_self, Nat.sub_self, pow_zero]
      | coe σ =>
        induction y using WithTop.recTopCoe with
        | top => rw [mu_coe_top hK, hcoe, htop, (hkey _ σ.2).2 (h _ σ.2)]
        | coe τ => rw [mu_coe_coe hK (WithTop.coe_le_coe.1 hxy), hcoe, hcoe]
  rw [h1, isEulerianSphere_iff]
  constructor
  · intro h
    refine ⟨hK, fun σ hσ => hcard σ (.inr hσ), ?_, fun σ hσ => h σ (.inr hσ)⟩
    simpa only [link_empty, card_empty, Nat.sub_zero] using h ∅ empty_mem_augFaces
  · rintro ⟨-, -, h0, h⟩ σ (rfl | hσ)
    · rwa [link_empty, card_empty, Nat.sub_zero]
    · exact h σ hσ

end Moebius

end TopComb.FaceNumbers
