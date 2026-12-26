module

public import TopComb.InvolutionSignature.EndLift
public import TopComb.InvolutionSignature.PieceForm
public import TopComb.FramedManifolds.PathPairs

@[expose] public section

/-!
# The form of a cylindrical end

Let `T` be an involution of a space `M` and let `L` be an open subset with `L ∪ T⁻¹(L) = M`. On the
end `M × (R₀, ∞)` with the involution `T × id` we consider the lower set
`L × (R₀, R₁) ∪ M × (R, ∞)`. Under the isomorphism `endLift` of its relative cohomology with the
cohomology of `L` the form of the end is, up to the sign `(-1)ʲ`, the form
`(x, x') ↦ ev(δ(x|_{L ∩ T⁻¹(L)} ⌣ T^*x'))` on `Hʲ⁺¹(L)`. Here `δ` is the connecting homomorphism of
the Mayer–Vietoris sequence of the cover of `M` by `L` and `T⁻¹(L)`, and `ev` is a functional on the
cohomology of `M` that depends only on `M` and on the orientation of the end.

* `TopComb.InvolutionSignature.unionCup_eq_of_isEndLift`: the product of two lifts;
* `TopComb.InvolutionSignature.endEval`: the functional `ev`;
* `TopComb.InvolutionSignature.endEval_eq`: it does not depend on the levels;
* `TopComb.InvolutionSignature.connectingForm`: the form on the cohomology of `L`;
* `TopComb.InvolutionSignature.quadIndex_form_endPiece`: the index of the form of the end;
* `TopComb.InvolutionSignature.endEval_ne_zero`: the functional is not zero if `M` is not empty.
-/

noncomputable section

open CategoryTheory Limits Set Topology TauCeti Opposite Simplicial Module
open TopComb.FramedManifolds TopComb.SimplexCochains

namespace TopComb.InvolutionSignature

section Products

variable {k : Type} [CommRing k] {M : Type} [TopologicalSpace M] {L U V : Set M} {R₀ R₁ R : ℝ}
  {j l n : ℕ}

theorem relRepresents_res {X : Type} [TopologicalSpace X] {A B : Set X} (h : A ⊆ B)
    {φ : Sing (TopCat.of X) n → k} {a : PairH k X B n}
    (hφ : RelRepresents (k := k) (M := ModuleCat.of k k) (X := TopCat.of X) φ a) :
    RelRepresents (k := k) (M := ModuleCat.of k k) (X := TopCat.of X) φ (res h n a) :=
  hφ.push (X := TopCat.of X) (TopCat.ofHom (ContinuousMap.id X)) h

/-- The product of the restrictions of `x ∈ Hᵖ(U)` and `x' ∈ Hᵖ(V)` to `U ∩ V`. -/
def interCup (U V : Set M) (h : j + j = l) :
    AbsH k U j →ₗ[k] AbsH k V j →ₗ[k] AbsH k (U ∩ V : Set M) l :=
  (cohomologyCup h).compl₁₂ (absPull (ContinuousMap.inclusion inter_subset_left) j)
    (absPull (ContinuousMap.inclusion inter_subset_right) j)

theorem represents_interCup (h : j + j = l) {ξ η : Sing (TopCat.of M) j → k} {x : AbsH k U j}
    {x' : AbsH k V j}
    (hx : Represents (k := k) (M := ModuleCat.of k k) (X := TopCat.of U)
      (fun σ ↦ ξ (push (inclusionOf (X := TopCat.of M) U) σ)) x)
    (hx' : Represents (k := k) (M := ModuleCat.of k k) (X := TopCat.of V)
      (fun σ ↦ η (push (inclusionOf (X := TopCat.of M) V) σ)) x') :
    Represents (k := k) (M := ModuleCat.of k k) (X := TopCat.of (U ∩ V : Set M))
      (fun σ ↦ prod (AddMonoidHom.mul (R := k)) h ξ η
        (push (inclusionOf (X := TopCat.of M) (U ∩ V)) σ)) (interCup U V h x x') :=
  (hx.push (TopCat.ofHom (ContinuousMap.inclusion inter_subset_left))).cup
    (hx'.push (TopCat.ofHom (ContinuousMap.inclusion inter_subset_right))) h

/-- The connecting homomorphism `Hˡ(U ∩ V; k) → Hˡ⁺¹(M; k)` of the Mayer–Vietoris sequence. -/
def connecting (k : Type) [CommRing k] (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (l : ℕ) : AbsH k (U ∩ V : Set M) l →ₗ[k] AbsH k M (l + 1) :=
  (TopCat.singularCohomologyMayerVietorisδ (X := TopCat.of M) (ModuleCat.of k k) k
    (ModuleCat.of k k) hU hV hUV l (l + 1) rfl).hom

/-- The restriction to the subset `univ`. -/
abbrev toUniv (k : Type) [CommRing k] (M : Type) [TopologicalSpace M] (n : ℕ) :
    AbsH k M n →ₗ[k] AbsH k (univ : Set M) n :=
  absPull ⟨Subtype.val, continuous_subtype_val⟩ n

/-- **The product of two lifts** is, up to sign, the lift of the image of the product under the
connecting homomorphism. -/
theorem unionCup_eq_of_isEndLift (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (h₀ : R₀ < R₁) (h₁ : R₁ < R) (h : (j + 1) + (j + 1) = l)
    (h' : (j + 1 + 1) + (j + 1 + 1) = l + 1 + 1) {x : AbsH k U (j + 1)} {x' : AbsH k V (j + 1)}
    {v : PairH k (M × Ioi R₀) (endLow R₀ U R₁ R) (j + 1 + 1)}
    {v' : PairH k (M × Ioi R₀) (endLow R₀ V R₁ R) (j + 1 + 1)}
    (hv : IsEndLift U R₁ R x v) (hv' : IsEndLift V R₁ R x' v')
    (hs : endLow R₀ U R₁ R ∪ endLow R₀ V R₁ R ⊆ endLow R₀ univ R₁ R) :
    unionCup (isOpen_endLow hU) (isOpen_endLow hV) h' v v' =
      (-1 : ℤ) ^ (j + 1) • res hs (l + 1 + 1) (endLift univ h₀ h₁ l (toUniv k M (l + 1)
        (connecting k hU hV hUV l (interCup U V h x x')))) := by
  obtain ⟨ξ, hξ, hv⟩ := hv
  obtain ⟨η, hη, hv'⟩ := hv'
  have h'' : (j + 1) + (j + 1 + 1) = l + 1 := by omega
  obtain ⟨ζ, κ, hζ, hκ⟩ := exists_prod_coboundary_sub hU hV hUV (cocycle_of_represents hξ)
    (cocycle_of_represents hη) h h'' (represents_interCup h hξ hη)
  have hζ' : Represents (k := k) (M := ModuleCat.of k k) (X := TopCat.of (univ : Set M))
      (fun σ ↦ ζ (push (inclusionOf (X := TopCat.of M) univ) σ)) (toUniv k M (l + 1)
        (connecting k hU hV hUV l (interCup U V h x x'))) := hζ.push _
  obtain ⟨w, hw⟩ := (show IsCocycle (coboundary (cutOff R₀ R₁ ζ)) from fun σ ↦
    congrFun (coboundary_coboundary _) σ).exists_relRepresents (k := k) (M := ModuleCat.of k k)
      (vanishesOn_coboundary_cutOff (L := univ) (R := R) h₁ (cocycle_of_represents hζ'))
  rw [← IsEndLift.eq_endLift h₀ h₁ ⟨ζ, hζ', hw⟩]
  let ε : ℤ := (-1) ^ (j + 1)
  let α := cutOff R₀ R₁ ξ
  let α' := cutOff R₀ R₁ η
  let θ : Sing (TopCat.of (M × Ioi R₀)) (l + 1) → k :=
    prod (AddMonoidHom.mul (R := k)) h'' α (coboundary α') - ε • cutOff R₀ R₁ ζ -
      coboundary (cutOff R₀ R₁ κ)
  have hw' : RelRepresents (k := k) (M := ModuleCat.of k k) (X := TopCat.of (M × Ioi R₀))
      (ε • coboundary (cutOff R₀ R₁ ζ)) (ε • res hs (l + 1 + 1) w) := by
    have := (relRepresents_res hs hw).smul ((ε : ℤ) : k)
    rwa [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul] at this
  have hb (σ) (hσ : Inside (below M R₀ R₁) σ) (hσ' :
      Inside U (push (TopCat.ofHom (endProj M R₀)) σ) ∨
        Inside V (push (TopCat.ofHom (endProj M R₀)) σ)) : θ σ = 0 := by
    have h₂ : prod (AddMonoidHom.mul (R := k)) h'' α (coboundary α') σ =
        prod (AddMonoidHom.mul (R := k)) h'' ξ (coboundary η)
          (push (TopCat.ofHom (endProj M R₀)) σ) :=
      congrArg₂ (· * ·) (cutOff_below ξ (hσ.face _ _ _)) (coboundary_cutOff_below η (hσ.face _ _ _))
    have h₃ := hκ _ hσ'
    change _ - ε • cutOff R₀ R₁ ζ σ - coboundary _ σ = 0
    rw [h₂, cutOff_below ζ hσ, coboundary_cutOff_below κ hσ]
    exact sub_eq_zero.2 h₃
  have ha (σ) (hσ : Inside (above M R₀ R) σ) : θ σ = 0 := by
    have h₂ : prod (AddMonoidHom.mul (R := k)) h'' α (coboundary α') σ = 0 :=
      (congrArg (· * _) (cutOff_above h₁ ξ (hσ.face _ _ _))).trans (zero_mul _)
    change _ - ε • cutOff R₀ R₁ ζ σ - coboundary _ σ = 0
    rw [h₂, cutOff_above h₁ ζ hσ, coboundary_cutOff_above h₁ κ hσ, smul_zero, sub_zero, sub_zero]
  refine unionCup_eq_of_coboundary (isOpen_endLow hU) (isOpen_endLow hV) h' hv hv' hw' (θ := θ)
    (vanishesOn_endLow h₁ (fun σ hσ hσ' ↦ hb σ hσ (Or.inl hσ')) ha)
    (vanishesOn_endLow h₁ (fun σ hσ hσ' ↦ hb σ hσ (Or.inr hσ')) ha) ?_
  rw [coboundary_sub, coboundary_sub, coboundary_coboundary, sub_zero, coboundary_zsmul,
    coboundary_prod, coboundary_coboundary, prod_zero, smul_zero, add_zero]

/-- The product of a map of `M` and the identity of the interval. -/
abbrev endMap (T : C(M, M)) (R₀ : ℝ) : C(M × Ioi R₀, M × Ioi R₀) := T.prodMap (ContinuousMap.id _)

theorem mapsTo_endMap (T : C(M, M)) (L : Set M) :
    MapsTo (endMap T R₀) (endLow R₀ (T ⁻¹' L) R₁ R) (endLow R₀ L R₁ R) := fun _ h ↦ h

/-- The map `T⁻¹(L) → L`. -/
abbrev preimageMap (T : C(M, M)) (L : Set M) : C(T ⁻¹' L, L) :=
  ⟨fun m ↦ ⟨T m, m.2⟩, by fun_prop⟩

theorem IsEndLift.pull (T : C(M, M)) {x : AbsH k L j}
    {v : PairH k (M × Ioi R₀) (endLow R₀ L R₁ R) (j + 1)} (h : IsEndLift L R₁ R x v) :
    IsEndLift (T ⁻¹' L) R₁ R (absPull (preimageMap T L) j x)
      (pairPull (endMap T R₀) (mapsTo_endMap T L) (j + 1) v) := by
  obtain ⟨ξ, hξ, hv⟩ := h
  refine ⟨fun σ ↦ ξ (push (TopCat.ofHom T) σ), hξ.push (TopCat.ofHom (preimageMap T L)), ?_⟩
  have h₁ := hv.push (X := TopCat.of (M × Ioi R₀)) (TopCat.ofHom (endMap T R₀))
    (mapsTo_endMap T L)
  have h₂ : (fun σ : Sing (TopCat.of (M × Ioi R₀)) j ↦
      cutOff R₀ R₁ ξ (push (TopCat.ofHom (endMap T R₀)) σ)) =
        cutOff R₀ R₁ fun σ ↦ ξ (push (TopCat.ofHom T) σ) := rfl
  rw [← h₂]
  exact (funext (coboundary_push (TopCat.ofHom (endMap T R₀)) (cutOff R₀ R₁ ξ))) ▸ h₁

/-- **The form on the cohomology of `L`** given by the connecting homomorphism and a functional
`ev`: `(x, x') ↦ ev(δ(x|_{L ∩ T⁻¹(L)} ⌣ T^*x'))`. -/
def connectingForm (T : C(M, M)) (hL : IsOpen L) (hT : L ∪ T ⁻¹' L = univ) (h : j + j = l)
    (ev : AbsH k M (l + 1) →ₗ[k] k) : AbsH k L j →ₗ[k] AbsH k L j →ₗ[k] k :=
  ((interCup L (T ⁻¹' L) h).compl₂ (absPull (preimageMap T L) j)).compr₂
    (ev ∘ₗ connecting k hL (hL.preimage T.continuous) hT l)

end Products

section Manifold

variable {k : Type} [CommRing k] {M : Type} [TopologicalSpace M] {L : Set M} {R₀ R₁ R : ℝ}
  {j l : ℕ}

theorem isCompact_compl_endLow [CompactSpace M] (h₀ : R₀ < R₁) :
    IsCompact (endLow R₀ (univ : Set M) R₁ R)ᶜ := by
  have h : Continuous fun z : M × Ioi R₀ ↦ (z.1, (z.2 : ℝ)) := by fun_prop
  have h₁ : IsCompact ((fun z : M × Ioi R₀ ↦ (z.1, (z.2 : ℝ))) ⁻¹' (univ ×ˢ Icc R₁ R)) := by
    refine IsInducing.isCompact_preimage' (IsInducing.id.prodMap IsInducing.subtypeVal)
      (isCompact_univ.prod isCompact_Icc) fun z hz ↦ ?_
    exact ⟨(z.1, ⟨z.2, h₀.trans_le hz.2.1⟩), rfl⟩
  refine h₁.of_isClosed_subset (isOpen_endLow isOpen_univ).isClosed_compl fun z hz ↦ ?_
  have h₂ : ¬ (z.1 ∈ univ ∧ (z.2 : ℝ) < R₁ ∨ R < z.2) := hz
  rw [not_or] at h₂
  exact ⟨mem_univ _, not_lt.1 fun h ↦ h₂.1 ⟨mem_univ _, h⟩, not_lt.1 h₂.2⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space M] [ChartedSpace E (M × Ioi R₀)] (o : HomologicalOrientation (M × Ioi R₀) E (l + 1 + 1))
  (hn : finrank ℝ E = l + 1 + 1)

/-- **The functional of the end** on the cohomology of `M` in the degree of its dimension: minus the
value of the lift on the fundamental class of the end. -/
def endEval [CompactSpace M] (h₀ : R₀ < R₁) (h₁ : R₁ < R) : AbsH k M (l + 1) →ₗ[k] k :=
  -(endFunctional o hn (isCompact_compl_endLow (R := R) h₀) ∘ₗ
    (endLift univ h₀ h₁ l).toLinearMap ∘ₗ toUniv k M (l + 1))

theorem endEval_eq_of_le [CompactSpace M] {S₁ S : ℝ} (h₀ : R₀ < R₁) (h₁ : R₁ < R)
    (h₀' : R₀ < S₁) (h₁' : S₁ < S) (h : S₁ ≤ R₁) (h' : R ≤ S) :
    endEval (k := k) o hn h₀ h₁ = endEval o hn h₀' h₁' := by
  have hs : endLow R₀ (univ : Set M) S₁ S ⊆ endLow R₀ univ R₁ R := fun z hz ↦
    hz.imp (fun h₂ ↦ ⟨h₂.1, h₂.2.trans_le h⟩) h'.trans_lt
  ext z
  refine congrArg Neg.neg ?_
  let a := endLift (k := k) univ h₀ h₁ l (toUniv k M (l + 1) z)
  refine (endFunctional_res_of_subset o hn (isCompact_compl_endLow (R := S) h₀')
    (isCompact_compl_endLow (R := R) h₀) hs a).symm.trans (congrArg _ ?_)
  obtain ⟨φ, hφ⟩ := exists_represents (k := k) (M := ModuleCat.of k k) (X := TopCat.of M) z
  have hφ' : Represents (k := k) (M := ModuleCat.of k k) (X := TopCat.of (univ : Set M))
    (fun σ ↦ φ (push (inclusionOf (X := TopCat.of M) univ) σ)) (toUniv k M (l + 1) z) := hφ.push _
  have hw (Q₁ Q : ℝ) (hQ : Q₁ < Q) : ∃ w : PairH k (M × Ioi R₀) (endLow R₀ univ Q₁ Q) (l + 1 + 1),
      RelRepresents (k := k) (M := ModuleCat.of k k) (X := TopCat.of (M × Ioi R₀))
        (coboundary (cutOff R₀ Q₁ φ)) w :=
    (show IsCocycle (coboundary (cutOff R₀ Q₁ φ)) from fun σ ↦
      congrFun (coboundary_coboundary _) σ).exists_relRepresents (k := k) (M := ModuleCat.of k k)
        (vanishesOn_coboundary_cutOff (L := univ) (R := Q) hQ (cocycle_of_represents hφ'))
  obtain ⟨w, hw₁⟩ := hw R₁ R h₁
  obtain ⟨w', hw₂⟩ := hw S₁ S h₁'
  have ha : a = w := (IsEndLift.eq_endLift h₀ h₁ ⟨φ, hφ', hw₁⟩).symm
  rw [ha]
  refine Eq.trans ?_ (IsEndLift.eq_endLift h₀' h₁' ⟨φ, hφ', hw₂⟩)
  refine sub_eq_zero.1 (Eq.trans (by rw [neg_one_smul, sub_eq_add_neg])
    (((relRepresents_res hs hw₁).add (hw₂.smul (-1))).eq_zero_iff.2
      ⟨cutOff R₀ R₁ φ - cutOff R₀ S₁ φ, ?_, ?_⟩))
  · refine vanishesOn_endLow h₁' (fun σ hb _ ↦ ?_) fun σ ha ↦ ?_
    · exact sub_eq_zero.2 ((cutOff_below φ fun t ↦ (hb t).trans_le h).trans
        (cutOff_below φ hb).symm)
    · exact sub_eq_zero.2 ((cutOff_above h₁ φ fun t ↦ h'.trans_lt (ha t)).trans
        (cutOff_above h₁' φ ha).symm)
  · rw [coboundary_sub, sub_eq_add_neg, neg_one_smul]

/-- **The functional of the end does not depend on the levels.** -/
theorem endEval_eq [CompactSpace M] {S₁ S : ℝ} (h₀ : R₀ < R₁) (h₁ : R₁ < R)
    (h₀' : R₀ < S₁) (h₁' : S₁ < S) :
    endEval (k := k) o hn h₀ h₁ = endEval o hn h₀' h₁' :=
  (endEval_eq_of_le o hn h₀ h₁ (lt_min h₀ h₀') ((min_le_left _ _).trans_lt
      (h₁.trans_le (le_max_left R S))) (min_le_left _ _) (le_max_left _ _)).trans
    (endEval_eq_of_le o hn h₀' h₁' (lt_min h₀ h₀') ((min_le_left _ _).trans_lt
      (h₁.trans_le (le_max_left R S))) (min_le_right _ _) (le_max_right _ _)).symm

/-- **The end as a piece** with the involution `T × id` and the lower set
`L × (R₀, R₁) ∪ M × (R, ∞)`. -/
@[simps]
def endPiece [CompactSpace M] (T : C(M, M)) (hL : IsOpen L) (hT : L ∪ T ⁻¹' L = univ)
    (h₀ : R₀ < R₁) (R : ℝ) : Piece (M × Ioi R₀) where
  T := endMap T R₀
  low := endLow R₀ L R₁ R
  up := endLow R₀ (T ⁻¹' L) R₁ R
  isOpen_low := isOpen_endLow hL
  isOpen_up := isOpen_endLow (hL.preimage T.continuous)
  mapsTo_up := mapsTo_endMap T L
  isCompact := by
    rw [endLow_union, hT]
    exact isCompact_compl_endLow h₀

/-- **The form of the end** on lifts. -/
theorem form_endPiece_endLift [CompactSpace M] (T : C(M, M)) (hL : IsOpen L)
    (hT : L ∪ T ⁻¹' L = univ) (h₀ : R₀ < R₁) (h₁ : R₁ < R) (h : (j + 1) + (j + 1) = l)
    (h' : (j + 1 + 1) + (j + 1 + 1) = l + 1 + 1) (x x' : AbsH k L (j + 1)) :
    (endPiece T hL hT h₀ R).form o hn h' (endLift L h₀ h₁ j x) (endLift L h₀ h₁ j x') =
      (-1 : ℤ) ^ j • connectingForm T hL hT h (endEval o hn h₀ h₁) x x' := by
  have hs : endLow R₀ L R₁ R ∪ endLow R₀ (T ⁻¹' L) R₁ R = endLow R₀ univ R₁ R :=
    endLow_union.trans (congrArg (endLow R₀ · R₁ R) hT)
  have h₂ := unionCup_eq_of_isEndLift hL (hL.preimage T.continuous) hT h₀ h₁ h h'
    (isEndLift_endLift h₀ h₁ x) ((isEndLift_endLift h₀ h₁ x').pull T) hs.subset
  refine (congrArg (endFunctional o hn (endPiece T hL hT h₀ R).isCompact)
    ((res_self _ _ _).trans h₂)).trans ((map_zsmul _ _ _).trans ?_)
  refine (congrArg ((-1 : ℤ) ^ (j + 1) • ·) (endFunctional_res_of_subset o hn
    (endPiece T hL hT h₀ R).isCompact (isCompact_compl_endLow (R := R) h₀) hs.subset _)).trans ?_
  rw [pow_succ, mul_neg_one, neg_smul, ← smul_neg]
  rfl

/-- **The index of the end**: the form of the end and the form
`(x, x') ↦ ev(δ(x|_{L ∩ T⁻¹(L)} ⌣ T^*x'))` on the cohomology of `L` have the same index. -/
theorem quadIndex_form_endPiece [CompactSpace M] (T : C(M, M)) (hL : IsOpen L)
    (hT : L ∪ T ⁻¹' L = univ) (h₀ : R₀ < R₁) (h₁ : R₁ < R) (hj : Even j)
    (h : (j + 1) + (j + 1) = l) (h' : (j + 1 + 1) + (j + 1 + 1) = l + 1 + 1) :
    quadIndex (LinearMap.BilinMap.toQuadraticMap
        ((endPiece T hL hT h₀ R).form (k := ℝ) o hn h')) =
      quadIndex (LinearMap.BilinMap.toQuadraticMap
        (connectingForm T hL hT h (endEval o hn h₀ h₁))) := by
  refine (quadIndex_eq_of_linearEquiv (endLift L h₀ h₁ j) fun x ↦ ?_).symm
  refine (form_endPiece_endLift o hn T hL hT h₀ h₁ h h' x x).trans ?_
  rw [hj.neg_one_pow, one_smul]
  rfl

/-- **The index of the end**, for a piece whose involution and whose open sets are those of the
end. -/
theorem Piece.quadIndex_form_eq_connectingForm [CompactSpace M] (P : Piece (M × Ioi R₀))
    (T : C(M, M)) (hL : IsOpen L) (hT : L ∪ T ⁻¹' L = univ) (h₀ : R₀ < R₁) (h₁ : R₁ < R)
    (hPT : P.T = endMap T R₀) (hlow : P.low = endLow R₀ L R₁ R)
    (hup : P.up = endLow R₀ (T ⁻¹' L) R₁ R) (hj : Even j) (h : (j + 1) + (j + 1) = l)
    (h' : (j + 1 + 1) + (j + 1 + 1) = l + 1 + 1) :
    quadIndex (LinearMap.BilinMap.toQuadraticMap (P.form (k := ℝ) o hn h')) =
      quadIndex (LinearMap.BilinMap.toQuadraticMap
        (connectingForm T hL hT h (endEval o hn h₀ h₁))) := by
  have hP : P = endPiece T hL hT h₀ R := by
    obtain ⟨T', low, up, _, _, _, _⟩ := P
    subst hPT hlow hup
    rfl
  rw [hP]
  exact quadIndex_form_endPiece o hn T hL hT h₀ h₁ hj h h'

end Manifold

section Nonzero

variable {k : Type} [Field k] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The cohomology of a nonempty space in degree zero is not zero. -/
theorem exists_ne_zero_absH (X : Type) [TopologicalSpace X] [Nonempty X] :
    ∃ κ : AbsH k X 0, κ ≠ 0 := by
  have hc : IsCocycle fun _ : Sing (TopCat.of X) 0 ↦ (1 : k) := fun σ ↦ by
    simp [coboundary, Fin.sum_univ_succ]
  obtain ⟨κ, hκ⟩ := hc.exists_represents (k := k) (M := ModuleCat.of k k)
  refine ⟨κ, fun h ↦ ?_⟩
  have h₁ : (fun _ : Sing (TopCat.of X) 0 ↦ (1 : k)) = 0 := hκ.eq_zero_iff.1 h
  exact one_ne_zero (congrFun h₁ (((TopCat.of X).toSSetObjEquiv _).symm
    (ContinuousMap.const _ (Classical.arbitrary X))))

/-- **The evaluation on the fundamental class is not zero** if the complement of `F` contains a
nonempty open set. -/
theorem endFunctional_ne_zero {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
    {n : ℕ} (o : HomologicalOrientation X E (n + 1)) (hn : finrank ℝ E = n + 1) {F U : Set X}
    (hF : IsCompact Fᶜ) (hU : IsOpen U) (hne : U.Nonempty) (hUF : Disjoint U F) :
    endFunctional (k := k) o hn hF ≠ 0 := by
  intro h₀
  let : ChartedSpace E U := (⟨U, hU⟩ : TopologicalSpace.Opens X).instChartedSpace
  have := hne.to_subtype
  obtain ⟨κ, hκ⟩ := exists_ne_zero_absH (k := k) U
  refine hκ (eq_zero_of_forall_endFunctional o hn (zero_add _) hF (ι := inclMap U)
    hU.isOpenEmbedding_subtypeVal (fun x hx ↦ disjoint_left.1 hUF x.2 hx) κ fun K hK hFK a ↦ ?_)
  obtain ⟨b, hb⟩ := (bijective_toOpen (k := k) hU K.isCompact.isClosed.isOpen_compl
    ((compl_compl _).subset.trans (hK.trans Subtype.range_val.subset)) (n + 1)).2
      (cupPull _ (ContinuousMap.id _) (zero_add _) (toOpen U _ _ a) κ)
  exact ⟨b, hb, LinearMap.congr_fun h₀ _⟩

/-- **The functional of the end is not zero** if `M` is not empty. -/
theorem endEval_ne_zero {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
    {R₀ R₁ R : ℝ} {l : ℕ} [ChartedSpace E (M × Ioi R₀)]
    (o : HomologicalOrientation (M × Ioi R₀) E (l + 1 + 1)) (hn : finrank ℝ E = l + 1 + 1)
    (h₀ : R₀ < R₁) (h₁ : R₁ < R) : endEval (k := k) o hn h₀ h₁ ≠ 0 := by
  intro h
  have hc : Continuous fun z : M × Ioi R₀ ↦ (z.2 : ℝ) := by fun_prop
  obtain ⟨r, hr₁, hr₂⟩ := exists_between h₁
  refine endFunctional_ne_zero (k := k) o hn (isCompact_compl_endLow (M := M) (R := R) h₀)
    (isOpen_Ioo.preimage hc)
    ⟨(Classical.arbitrary M, ⟨r, h₀.trans hr₁⟩), hr₁, hr₂⟩
    (disjoint_left.2 fun z hz hz' ↦ hz'.elim (fun h ↦ lt_asymm hz.1 h.2) (lt_asymm hz.2)) ?_
  refine LinearMap.ext fun a ↦ ?_
  obtain ⟨y, rfl⟩ := (endLift (k := k) univ h₀ h₁ l).surjective a
  obtain ⟨z, rfl⟩ := (bijective_absPull_of_homotopyEquiv (k := k)
    (Homeomorph.Set.univ M).toHomotopyEquiv (l + 1)).2 y
  exact neg_eq_zero.1 (LinearMap.congr_fun h z)

end Nonzero

end TopComb.InvolutionSignature
