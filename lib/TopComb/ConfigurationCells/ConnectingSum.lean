module

public import TopComb.ConfigurationCells.ConnectingClass
public import TopComb.ClassifyingSpaces.Circle.NumerableThom

@[expose] public section

/-!
# The connecting map of a cover for disjoint closed sets

Let `S i` be closed subsets of a space with pairwise disjoint open neighbourhoods `V i`, where `i`
runs over a finite set. The Mayer–Vietoris connecting map of the cover by the complement of `⋃ S i`
and by `⋃ V i` is the sum of the connecting maps of the covers by the complement of `S i` and by
`V i` (`connecting_eq_sum`).

For open subsets `U`, `V` of a space with union `X` and intersection `L` the connecting map is
written as a map `delta : Hⁱ(L) → Hⁱ⁺¹(X)`. It is natural (`pull_delta`, `res_delta`), it vanishes
on the classes that extend to `U` or to `V` (`delta_res_left`, `delta_res_right`), and its image
consists of the classes that vanish on `U` and on `V` (`exists_delta_eq`).
-/

noncomputable section

namespace TopComb.ConfigurationCells

open CategoryTheory Module Topology TauCeti
open TopComb.Height (F R H)
open TopComb.Postnikov (pull pull_comp pull_id)

variable {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z']

/-! ### Disjoint closed sets -/

/-- The connecting map of a cover by smaller sets. -/
theorem connecting_res {U V U' V' : Set Z} (hU : IsOpen U) (hV : IsOpen V) (h : U ∪ V = Set.univ)
    (hU' : IsOpen U') (hV' : IsOpen V') (h' : U' ∪ V' = Set.univ) (h₁ : U' ⊆ U) (h₂ : V' ⊆ V)
    {i : ℕ} (x : H ↥(U ∩ V) i) :
    connecting hU' hV' h' i (res (Set.inter_subset_inter h₁ h₂) i x) = connecting hU hV h i x :=
  (pull_connecting hU hV h hU' hV' h' (ContinuousMap.id Z) h₁ h₂ x).symm.trans (pull_id _)

/-- The connecting map vanishes on the classes that extend to `U`. -/
theorem connecting_res_left {U V : Set Z} (hU : IsOpen U) (hV : IsOpen V) (h : U ∪ V = Set.univ)
    {i : ℕ} (u : H U i) : connecting hU hV h i (res Set.inter_subset_left i u) = 0 := by
  have h₁ : fromProd U V i (u, 0) = res Set.inter_subset_left i u := by simp [fromProd]
  exact h₁ ▸ (exact_baseFromProd_δ (Y := TopCat.of Z) (M := R) hU hV h i).apply_apply_eq_zero _

/-- The connecting map vanishes on the classes that extend to `V`. -/
theorem connecting_res_right {U V : Set Z} (hU : IsOpen U) (hV : IsOpen V) (h : U ∪ V = Set.univ)
    {i : ℕ} (v : H V i) : connecting hU hV h i (res Set.inter_subset_right i v) = 0 := by
  have h₁ : fromProd U V i (0, -v) = res Set.inter_subset_right i v := by simp [fromProd]
  exact h₁ ▸ (exact_baseFromProd_δ (Y := TopCat.of Z) (M := R) hU hV h i).apply_apply_eq_zero _

/-- A class on the first of two disjoint open sets extends by zero to the union. -/
theorem exists_extension_by_zero {A B X : Set Z} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) (hX : A ∪ B = X) {i : ℕ} (x : H A i) :
    ∃ y : H X i, res (Set.subset_union_left.trans hX.subset) i y = x ∧
      res (Set.subset_union_right.trans hX.subset) i y = 0 := by
  subst hX
  obtain ⟨δ, h₁, -⟩ := exists_mayerVietoris hA hB
  have : IsEmpty ↥(A ∩ B) := Set.isEmpty_coe_sort.mpr hAB.inter_eq
  have : Subsingleton (H ↥(A ∩ B) i) := by
    have hL : IsLink 0 ↥(A ∩ B) := isLink_zero
    have := hL.finite i
    exact finrank_zero_iff.mp ((hL.finrank_eq i).trans rfl)
  obtain ⟨y, hy⟩ := (h₁ i (x, 0)).mp (Subsingleton.elim _ _)
  exact ⟨y, congrArg Prod.fst hy, congrArg Prod.snd hy⟩

/-- A class on the union of disjoint open sets is determined by its restrictions. -/
theorem eq_of_res_iUnion {ι : Type} {A : ι → Set Z} (hA : ∀ k, IsOpen (A k))
    (hd : Pairwise (Function.onFun Disjoint A)) {B : Set Z} (hB : B = ⋃ k, A k)
    (hsub : ∀ k, A k ⊆ B) {i : ℕ} {z z' : H B i}
    (hz : ∀ k, res (hsub k) i z = res (hsub k) i z') : z = z' := by
  subst hB
  have h := (bijective_restrict_iUnion_disjoint (Y := TopCat.of Z) (W := A) R hA hd i).injective
  refine h (funext fun k ↦ ?_)
  exact hz k

/-- **The connecting map for disjoint closed sets.** Let `S k` be finitely many sets with open
complements and with pairwise disjoint open neighbourhoods `V k`. For the complement `U` of
`⋃ S k` and `V' = ⋃ V k` the connecting map is the sum of those for the complement of `S k` and
`V k`. -/
theorem connecting_eq_sum {ι : Type} [Fintype ι] {S V : ι → Set Z} (hS : ∀ k, IsOpen (S k)ᶜ)
    (hV : ∀ k, IsOpen (V k)) (hd : Pairwise (Function.onFun Disjoint V))
    (hSV : ∀ k, (S k)ᶜ ∪ V k = Set.univ) {U V' : Set Z} (hU : IsOpen U) (hV' : IsOpen V')
    (h : U ∪ V' = Set.univ) (hUS : ∀ z, z ∈ U ↔ ∀ k, z ∉ S k) (hVV : V' = ⋃ k, V k)
    (hsub : ∀ k, (S k)ᶜ ∩ V k ⊆ U ∩ V') {i : ℕ} (x : H ↥(U ∩ V') i) :
    connecting hU hV' h i x = ∑ k, connecting (hS k) (hV k) (hSV k) i (res (hsub k) i x) := by
  classical
  have hSk (k) : S k ⊆ V k := fun z hz ↦
    ((Set.eq_univ_iff_forall.mp (hSV k) z).resolve_left fun h ↦ h hz)
  have hVk (k) : V k ⊆ V' := hVV ▸ Set.subset_iUnion V k
  -- the class `x` on the part of `k`, extended by zero
  have hex (k) : ∃ y : H ↥((S k)ᶜ ∩ V') i,
      res (Set.inter_subset_inter subset_rfl (hVk k)) i y = res (hsub k) i x ∧
      ∀ m, m ≠ k → ∀ hm : (S m)ᶜ ∩ V m ⊆ (S k)ᶜ ∩ V', res hm i y = 0 := by
    obtain ⟨y, h₁, h₂⟩ := exists_extension_by_zero (A := (S k)ᶜ ∩ V k)
      (B := ⋃ m : {m // m ≠ k}, V m.1) (X := (S k)ᶜ ∩ V') ((hS k).inter (hV k))
      (isOpen_iUnion fun m ↦ hV m.1) (Set.disjoint_iUnion_right.mpr fun m ↦
        (hd m.2.symm).mono_left Set.inter_subset_right) (by
        ext z
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, hVV,
          Subtype.exists]
        constructor
        · rintro (⟨h₁, h₂⟩ | ⟨m, hm, hz⟩)
          · exact ⟨h₁, k, h₂⟩
          · exact ⟨fun hzk ↦ Set.disjoint_left.mp (hd hm) hz (hSk k hzk), m, hz⟩
        · rintro ⟨h₁, m, hm⟩
          by_cases hmk : m = k
          · subst hmk
            exact .inl ⟨h₁, hm⟩
          · exact .inr ⟨m, hmk, hm⟩) (res (hsub k) i x)
    refine ⟨y, h₁, fun m hm hmk ↦ ?_⟩
    have hm' : (S m)ᶜ ∩ V m ⊆ ⋃ m : {m // m ≠ k}, V m.1 :=
      Set.inter_subset_right.trans (Set.subset_iUnion (fun m : {m // m ≠ k} ↦ V m.1) ⟨m, hm⟩)
    have := congrArg (res hm' i) h₂
    rwa [res_res, map_zero] at this
  choose y hy₁ hy₂ using hex
  have hUk (k) : U ⊆ (S k)ᶜ := fun z hz ↦ (hUS z).mp hz k
  have hx : x = ∑ k, res (Set.inter_subset_inter (hUk k) subset_rfl) i (y k) := by
    have hu : U ∩ V' = ⋃ k, (S k)ᶜ ∩ V k := by
      refine subset_antisymm (fun z hz ↦ ?_) (Set.iUnion_subset hsub)
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hVV ▸ hz.2)
      exact Set.mem_iUnion.mpr ⟨k, hUk k hz.1, hk⟩
    refine eq_of_res_iUnion (fun k ↦ (hS k).inter (hV k)) (fun k m hkm ↦
      (hd hkm).mono Set.inter_subset_right Set.inter_subset_right) hu hsub fun m ↦ ?_
    rw [map_sum, Finset.sum_eq_single m, res_res, hy₁]
    · intro k _ hkm
      rw [res_res]
      exact hy₂ k m hkm.symm _
    · simp
  have hc (k) : (S k)ᶜ ∪ V' = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ (Set.eq_univ_iff_forall.mp (hSV k) z).imp id fun h ↦ hVk k h
  have key (k) : connecting hU hV' h i (res (Set.inter_subset_inter (hUk k) subset_rfl) i (y k)) =
      connecting (hS k) (hV k) (hSV k) i (res (hsub k) i x) :=
    (connecting_res (hS k) hV' (hc k) hU hV' h (hUk k) subset_rfl (y k)).trans
      ((connecting_res (hS k) hV' (hc k) (hS k) (hV k) (hSV k) subset_rfl (hVk k) (y k)).symm.trans
        (congrArg _ (hy₁ k)))
  rw [← Finset.sum_congr rfl fun k _ ↦ key k, ← map_sum, ← hx]

/-! ### The connecting map for two open subsets -/

section Delta

variable {U V X L : Set Z}

/-- The map from the intersection, formed in the subspace `X`, to the intersection `L`. -/
def interMap (hL : U ∩ V = L) : C(↥({x : X | x.1 ∈ U} ∩ {x : X | x.1 ∈ V}), L) :=
  ⟨fun x ↦ ⟨x.1.1, hL.subset x.2⟩, by fun_prop⟩

/-- The connecting map `Hⁱ(L) → Hⁱ⁺¹(X)` of the Mayer–Vietoris sequence for two open sets with
union `X` and intersection `L`. -/
def delta (hU : IsOpen U) (hV : IsOpen V) (hX : U ∪ V = X) (hL : U ∩ V = L) (i : ℕ) :
    H L i →ₗ[F] H X (i + 1) :=
  connecting (U := {x : X | x.1 ∈ U}) (V := {x : X | x.1 ∈ V})
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
    (Set.eq_univ_of_forall fun x ↦ hX.symm.subset x.2) i ∘ₗ (pull (interMap hL) R i).hom

variable (hU : IsOpen U) (hV : IsOpen V) (hX : U ∪ V = X) (hL : U ∩ V = L)

/-- The connecting map is natural for maps from a space with an open cover. -/
theorem pull_delta {U' V' : Set Z'} (hU' : IsOpen U') (hV' : IsOpen V')
    (h' : U' ∪ V' = Set.univ) (f : C(Z', X)) (hfU : ∀ z ∈ U', (f z).1 ∈ U)
    (hfV : ∀ z ∈ V', (f z).1 ∈ V) (f' : C(↥(U' ∩ V'), L)) (hf : ∀ z, (f' z).1 = (f z.1).1)
    {i : ℕ} (x : H L i) :
    pull f R (i + 1) (delta hU hV hX hL i x) = connecting hU' hV' h' i (pull f' R i x) := by
  have hfU' : Set.MapsTo f U' {x : X | x.1 ∈ U} := fun z hz ↦ hfU z hz
  have hfV' : Set.MapsTo f V' {x : X | x.1 ∈ V} := fun z hz ↦ hfV z hz
  rw [delta, LinearMap.comp_apply, pull_connecting (hU.preimage continuous_subtype_val)
    (hV.preimage continuous_subtype_val) _ hU' hV' h' f hfU' hfV']
  refine congrArg _ ((pull_comp _ _ R i x).symm.trans ?_)
  have hf' : (interMap hL).comp ⟨(hfU'.inter_inter hfV').restrict,
      f.continuous.restrict (hfU'.inter_inter hfV')⟩ = f' :=
    ContinuousMap.ext fun z ↦ Subtype.ext (hf z).symm
  exact congrArg (fun g ↦ pull g R i x) hf'

/-- The connecting map is compatible with restrictions. -/
theorem res_delta {U' V' X' L' : Set Z} (hU' : IsOpen U') (hV' : IsOpen V') (hX' : U' ∪ V' = X')
    (hL' : U' ∩ V' = L') (h₁ : U' ⊆ U) (h₂ : V' ⊆ V) (h₃ : X' ⊆ X) (h₄ : L' ⊆ L) {i : ℕ}
    (x : H L i) :
    res h₃ (i + 1) (delta hU hV hX hL i x) = delta hU' hV' hX' hL' i (res h₄ i x) := by
  have := pull_delta hU hV hX hL (hU'.preimage continuous_subtype_val)
    (hV'.preimage continuous_subtype_val) (Set.eq_univ_of_forall fun x ↦ hX'.symm.subset x.2)
    (ContinuousMap.inclusion h₃) (fun _ h ↦ h₁ h) (fun _ h ↦ h₂ h)
    ((ContinuousMap.inclusion h₄).comp (interMap hL')) (fun _ ↦ rfl) x
  rw [pull_comp] at this
  exact this

/-- The classes in the image of the connecting map vanish on the spaces that are mapped to `U`. -/
theorem pull_delta_eq_zero (f : C(Z', X)) (hf : ∀ z, (f z).1 ∈ U) {i : ℕ} (x : H L i) :
    pull f R (i + 1) (delta hU hV hX hL i x) = 0 := by
  let f' : C(Z', {x : X | x.1 ∈ U}) := ⟨fun z ↦ ⟨f z, hf z⟩, f.continuous.subtype_mk _⟩
  have h : f = (ContinuousMap.subtypeVal {x : X | x.1 ∈ U}).comp f' := rfl
  have h₁ : pull (ContinuousMap.subtypeVal {x : X | x.1 ∈ U}) R (i + 1)
      (delta hU hV hX hL i x) = 0 :=
    pull_subtypeVal_connecting (U := {x : X | x.1 ∈ U}) (V := {x : X | x.1 ∈ V})
      (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
      (Set.eq_univ_of_forall fun x ↦ hX.symm.subset x.2) (pull (interMap hL) R i x)
  rw [h, pull_comp, h₁, map_zero]

theorem delta_res_left (h : L ⊆ U) {i : ℕ} (u : H U i) :
    delta hU hV hX hL i (res h i u) = 0 := by
  let f : C({x : X | x.1 ∈ U}, U) := ⟨fun x ↦ ⟨x.1.1, x.2⟩, by fun_prop⟩
  have h₁ : pull (interMap hL) R i (res h i u) =
      res (Set.inter_subset_left (t := {x : X | x.1 ∈ V})) i (pull f R i u) :=
    (pull_comp (interMap hL) (ContinuousMap.inclusion h) R i u).symm.trans
      (pull_comp (ContinuousMap.inclusion _) f R i u)
  exact (congrArg _ h₁).trans (connecting_res_left _ _ _ _)

theorem delta_res_right (h : L ⊆ V) {i : ℕ} (v : H V i) :
    delta hU hV hX hL i (res h i v) = 0 := by
  let f : C({x : X | x.1 ∈ V}, V) := ⟨fun x ↦ ⟨x.1.1, x.2⟩, by fun_prop⟩
  have h₁ : pull (interMap hL) R i (res h i v) =
      res (Set.inter_subset_right (s := {x : X | x.1 ∈ U})) i (pull f R i v) :=
    (pull_comp (interMap hL) (ContinuousMap.inclusion h) R i v).symm.trans
      (pull_comp (ContinuousMap.inclusion _) f R i v)
  exact (congrArg _ h₁).trans (connecting_res_right _ _ _ _)

theorem delta_eq_zero_of_isConstant {i : ℕ} {x : H L i} (hx : IsConstant x) :
    delta hU hV hX hL i x = 0 := by
  obtain ⟨u, rfl⟩ := hx
  have hLU : L ⊆ U := hL ▸ Set.inter_subset_left
  rw [← delta_res_left hU hV hX hL hLU (pull (ContinuousMap.const U ()) R i u)]
  exact congrArg _ (pull_comp (ContinuousMap.inclusion hLU) (ContinuousMap.const U ()) R i u)

/-- A class on `X` that vanishes on `U` and on `V` is in the image of the connecting map. -/
theorem exists_delta_eq (hUX : U ⊆ X) (hVX : V ⊆ X) {i : ℕ} (y : H X (i + 1))
    (h₁ : res hUX (i + 1) y = 0) (h₂ : res hVX (i + 1) y = 0) :
    ∃ x, delta hU hV hX hL i x = y := by
  let f₁ : C({x : X | x.1 ∈ U}, U) := ⟨fun x ↦ ⟨x.1.1, x.2⟩, by fun_prop⟩
  let f₂ : C({x : X | x.1 ∈ V}, V) := ⟨fun x ↦ ⟨x.1.1, x.2⟩, by fun_prop⟩
  have e₁ : pull (ContinuousMap.subtypeVal {x : X | x.1 ∈ U}) R (i + 1) y = 0 :=
    ((pull_comp f₁ (ContinuousMap.inclusion hUX) R (i + 1) y).trans
      (congrArg (pull f₁ R (i + 1)) h₁)).trans (map_zero _)
  have e₂ : pull (ContinuousMap.subtypeVal {x : X | x.1 ∈ V}) R (i + 1) y = 0 :=
    ((pull_comp f₂ (ContinuousMap.inclusion hVX) R (i + 1) y).trans
      (congrArg (pull f₂ R (i + 1)) h₂)).trans (map_zero _)
  obtain ⟨x, hx⟩ := (exact_δ_baseToProd (Y := TopCat.of X) (M := R) (U := {x : X | x.1 ∈ U})
    (V := {x : X | x.1 ∈ V}) (hU.preimage continuous_subtype_val)
    (hV.preimage continuous_subtype_val) (Set.eq_univ_of_forall fun x ↦ hX.symm.subset x.2) i
    y).mp (Prod.ext e₁ e₂)
  let g : C(L, ↥({x : X | x.1 ∈ U} ∩ {x : X | x.1 ∈ V})) :=
    ⟨fun x ↦ ⟨⟨x.1, hUX (hL.symm.subset x.2).1⟩, hL.symm.subset x.2⟩, by fun_prop⟩
  refine ⟨pull g R i x, ?_⟩
  have h₃ : pull (interMap hL) R i (pull g R i x) = x :=
    (pull_comp (interMap hL) g R i x).symm.trans (pull_id x)
  exact (congrArg _ h₃).trans hx

end Delta

end TopComb.ConfigurationCells
