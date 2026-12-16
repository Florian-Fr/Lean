module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Strong general position and full independence

Definition 10 and Theorem 11 of arXiv:2205.04776 (F. Frick, R. A. Jeffs, *Colorful Words and
`d`-Tverberg Complexes*).

A finite set `P ⊆ ℝ^d` is in strong general position (`StrongGeneralPosition`) if for all
pairwise disjoint `P_1, …, P_r ⊆ P` the affine hulls meet in the expected dimension:
`dim ⋂ aff(P_i) = max {-1, d - ∑ (d - dim aff(P_i))}`, where the empty set has dimension `-1`
(`affDim`). Full independence (`FullyIndependent`, Doignon and Valette) is the same condition
for projective hulls in `ℝP^d ⊇ ℝ^d`. Projective subspaces of `ℝP^d` are the linear subspaces of
`ℝ^{d+1}`, the point `x ∈ ℝ^d` is the line through `(x, 1)` (`homLift`), the projective hull of
`S` is the span of the lifts (`projectiveHull`), and the projective dimension of a subspace is its
linear dimension minus one (`projectiveDim`). `StrongGenPos` (`Prescribable/Inputs.lean`,
Perles–Sigron) states strong general position for indexed families, in terms of codimensions.

`exists_subset_strongGeneralPosition_fullyIndependent` (Theorem 11): for all `n` and `d` there
is `N ≥ 1` such that every set of `N` points in general position in `ℝ^d` contains `n` points in
strong general position that are fully independent.

The proof follows the paper. Full independence makes sense for any finite set of vectors of
`ℝ^{d+1}` (`LinearFullyIndependent`, dimensions counted in `ℕ`, where truncated subtraction
gives the maximum with `0`). The `d` points at infinity `(e_i, 0)` (`infPts`) span the hyperplane
at infinity `H`. If the lifts of `P` together with `infPts` are fully independent, then `P` is
fully independent, and in strong general position: the intersection of the affine hulls is the
trace of the intersection `W` of the projective hulls on the affine chart, and `W` cannot be a
nonzero subspace of `H`, since adding `H` as one more part lowers the dimension of `W` by one
(`fullyIndependent_of_linear`, `strongGeneralPosition_of_linear`).

Points are added one at a time by Lemma 1 of Doignon and Valette
(`LinearFullyIndependent.insert`): a vector outside every proper subspace
`span(Z_r) + ⋂_{i<r} span(Z_i)`, for pairwise disjoint `Z_1, …, Z_r ⊆ Z`, keeps `Z` fully
independent. These subspaces lie in a finite family (`dvSubspaces Z`) with at most
`2^|Z| · 2^(2^|Z|)` members, and a proper subspace contains the lifts of at most `d` points of a
set in general position (`card_filter_homLift_mem_le`). So among more than `d` times that many
points one can be added (`exists_subset_linearFullyIndependent`).
-/

noncomputable section

open Finset Module Function

namespace TopComb

/-! ### The definitions -/

/-- The dimension of an affine subspace, `-1` for the empty subspace. -/
def affDim {E : Type*} [AddCommGroup E] [Module ℝ E] (A : AffineSubspace ℝ E) : ℤ :=
  open scoped Classical in
  if (A : Set E).Nonempty then (finrank ℝ A.direction : ℤ) else -1

/-- Strong general position (Definition 10 of arXiv:2205.04776): for any `r ≥ 1` and any
pairwise disjoint subsets `P_1, …, P_r ⊆ P`,
`dim ⋂ aff(P_i) = max {-1, d - ∑ (d - dim aff(P_i))}`. -/
def StrongGeneralPosition (d : ℕ) (P : Finset (Fin d → ℝ)) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ Q : Fin r → Finset (Fin d → ℝ), (∀ i, Q i ⊆ P) →
    Pairwise (Disjoint on Q) →
    affDim (⨅ i, affineSpan ℝ (Q i : Set (Fin d → ℝ))) =
      max (-1) ((d : ℤ) - ∑ i, ((d : ℤ) - affDim (affineSpan ℝ (Q i : Set (Fin d → ℝ)))))

/-- The vector `(x, 1) ∈ ℝ^{d+1}`, whose line is the point `x` of `ℝ^d ⊆ ℝP^d`. -/
def homLift {d : ℕ} (x : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.snoc x 1

/-- The projective hull of `S ⊆ ℝ^d` in `ℝP^d`, as the linear subspace of `ℝ^{d+1}` spanned by
the lifts `(x, 1)`, `x ∈ S`. -/
def projectiveHull {d : ℕ} (S : Set (Fin d → ℝ)) : Submodule ℝ (Fin (d + 1) → ℝ) :=
  Submodule.span ℝ (homLift '' S)

/-- The dimension of the projective subspace given by a linear subspace: one less than its linear
dimension (`-1` for the empty projective subspace). -/
def projectiveDim {V : Type*} [AddCommGroup V] [Module ℝ V] (W : Submodule ℝ V) : ℤ :=
  (finrank ℝ W : ℤ) - 1

/-- Full independence (Doignon and Valette; Section 2.1 of arXiv:2205.04776): the condition of
Definition 10 with projective hulls in `ℝP^d` in place of affine hulls. -/
def FullyIndependent (d : ℕ) (P : Finset (Fin d → ℝ)) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ Q : Fin r → Finset (Fin d → ℝ), (∀ i, Q i ⊆ P) →
    Pairwise (Disjoint on Q) →
    projectiveDim (⨅ i, projectiveHull (Q i : Set (Fin d → ℝ))) =
      max (-1) ((d : ℤ) - ∑ i, ((d : ℤ) - projectiveDim (projectiveHull (Q i : Set (Fin d → ℝ)))))

/-! ### Full independence of vectors and the lemma of Doignon and Valette -/

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [DecidableEq V]

/-- A finite set `Z` of vectors is fully independent: for pairwise disjoint `Y_i ⊆ Z`, the
spans meet in dimension `max {0, dim V - ∑ (dim V - dim span Y_i)}`. -/
def LinearFullyIndependent (Z : Finset V) : Prop :=
  ∀ (ι : Type) [Fintype ι] (Y : ι → Finset V), (∀ i, Y i ⊆ Z) → Pairwise (Disjoint on Y) →
    finrank ℝ ↥(⨅ i, Submodule.span ℝ (Y i : Set V)) =
      finrank ℝ V - ∑ i, (finrank ℝ V - finrank ℝ ↥(Submodule.span ℝ (Y i : Set V)))

omit [DecidableEq V] in
theorem finrank_sup_span_singleton_of_notMem {X : Submodule ℝ V} {p : V}
    (hp : p ∉ X) : finrank ℝ ↥(X ⊔ ℝ ∙ p) = finrank ℝ X + 1 := by
  have h0 : p ≠ 0 := fun h => hp (h ▸ X.zero_mem)
  have hinf : X ⊓ ℝ ∙ p = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    obtain ⟨hvX, hvp⟩ := Submodule.mem_inf.1 hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hvp
    by_cases hc : c = 0
    · simp [hc]
    · have := X.smul_mem c⁻¹ hvX
      rw [inv_smul_smul₀ hc] at this
      exact absurd this hp
  have := Submodule.finrank_sup_add_finrank_inf_eq X (ℝ ∙ p)
  rw [hinf, finrank_bot, finrank_span_singleton h0] at this
  omega

/-- Lemma 1 of Doignon and Valette (*Radon partitions and a new notion of independence in affine
and projective spaces*, Mathematika 24, 1977), cited in the proof of Theorem 11 of
arXiv:2205.04776: if `Z` is fully independent and `p` avoids every proper subspace
`span(Y_j) + ⋂_{i ≠ j} span(Y_i)` for pairwise disjoint `Y_i ⊆ Z`, then `Z ∪ {p}` is fully
independent. -/
theorem LinearFullyIndependent.insert {Z : Finset V} (hZ : LinearFullyIndependent Z) {p : V}
    (hp : ∀ (ι : Type) [Fintype ι] (Y : ι → Finset V) (j : ι), (∀ i, Y i ⊆ Z) →
      Pairwise (Disjoint on Y) →
      Submodule.span ℝ (Y j : Set V) ⊔ (⨅ (i) (_ : i ≠ j), Submodule.span ℝ (Y i : Set V)) ≠ ⊤ →
      p ∉ Submodule.span ℝ (Y j : Set V) ⊔ ⨅ (i) (_ : i ≠ j), Submodule.span ℝ (Y i : Set V)) :
    LinearFullyIndependent (insert p Z) := by
  classical
  unfold LinearFullyIndependent
  intro ι _ Y hYZ hdisj
  by_cases hpY : ∃ j, p ∈ Y j
  swap
  · push Not at hpY
    exact hZ ι Y (fun i => (Finset.subset_insert_iff_of_notMem (hpY i)).1 (hYZ i)) hdisj
  obtain ⟨j, hj⟩ := hpY
  have hpi : ∀ i, i ≠ j → p ∉ Y i := fun i hi hpi =>
    Finset.disjoint_left.1 (hdisj hi) hpi hj
  set Y' : ι → Finset V := Function.update Y j ((Y j).erase p) with hY'
  have hY'j : Y' j = (Y j).erase p := by simp [Y']
  have hY'i : ∀ i, i ≠ j → Y' i = Y i := fun i hi => by simp [Y', hi]
  have hY'Z : ∀ i, Y' i ⊆ Z := by
    intro i
    by_cases hi : i = j
    · subst hi
      rw [hY'j]
      intro x hx
      obtain ⟨hxp, hx⟩ := Finset.mem_erase.1 hx
      exact (Finset.mem_insert.1 (hYZ i hx)).resolve_left hxp
    · rw [hY'i i hi]
      exact (Finset.subset_insert_iff_of_notMem (hpi i hi)).1 (hYZ i)
  have hY'sub : ∀ i, Y' i ⊆ Y i := by
    intro i
    by_cases hi : i = j
    · subst hi
      rw [hY'j]
      exact Finset.erase_subset _ _
    · rw [hY'i i hi]
  have hdisj' : Pairwise (Disjoint on Y') := fun a b hab =>
    (hdisj hab).mono (hY'sub a) (hY'sub b)
  set D := finrank ℝ V with hD
  set B := Submodule.span ℝ (((Y j).erase p : Finset V) : Set V) with hB
  set A := ⨅ (i) (_ : i ≠ j), Submodule.span ℝ (Y i : Set V) with hA
  have hYj : Submodule.span ℝ (Y j : Set V) = B ⊔ ℝ ∙ p := by
    rw [hB]
    conv_lhs => rw [← Finset.insert_erase hj]
    rw [Finset.coe_insert, Submodule.span_insert, sup_comm]
  have hW : (⨅ i, Submodule.span ℝ (Y i : Set V)) = (B ⊔ ℝ ∙ p) ⊓ A := by
    rw [iInf_split_single _ j, hYj]
  have hA' : (⨅ (i) (_ : i ≠ j), Submodule.span ℝ (Y' i : Set V)) = A := by
    refine iInf_congr fun i => iInf_congr fun hi => ?_
    rw [hY'i i hi]
  have hW' : (⨅ i, Submodule.span ℝ (Y' i : Set V)) = B ⊓ A := by
    rw [iInf_split_single _ j, hY'j, hA']
  set g : ι → ℕ := fun i => D - finrank ℝ ↥(Submodule.span ℝ (Y i : Set V)) with hg
  set σ := ∑ i ∈ univ.erase j, g i with hσ
  -- the dimension of `A`
  have hdimA : finrank ℝ A = D - σ := by
    have h := hZ {i // i ≠ j} (fun i => Y' i) (fun i => hY'Z i)
      (fun a b hab => hdisj' (fun h => hab (Subtype.ext h)))
    have hinf : (⨅ i : {i // i ≠ j}, Submodule.span ℝ (Y' i : Set V)) = A := by
      rw [← hA', iInf_subtype']
    rw [hinf] at h
    rw [h, hσ, Finset.sum_subtype (p := fun i => i ≠ j) (univ.erase j) (fun i => by simp)]
    congr 1
    refine Fintype.sum_congr _ _ fun i => ?_
    rw [hY'i i i.2]
  -- the dimension of `B ⊓ A`
  have hdimBA : finrank ℝ ↥(B ⊓ A) = D - ((D - finrank ℝ B) + σ) := by
    have h := hZ ι Y' hY'Z hdisj'
    rw [hW', ← Finset.add_sum_erase _ _ (mem_univ j), hY'j] at h
    rw [h, hσ]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hY'i i (Finset.ne_of_mem_erase hi)]
  have hsum : ∑ i, (D - finrank ℝ ↥(Submodule.span ℝ (Y i : Set V))) =
      (D - finrank ℝ ↥(B ⊔ ℝ ∙ p)) + σ := by
    rw [← Finset.add_sum_erase _ _ (mem_univ j), hYj]
  rw [hW, hsum]
  have hBle : finrank ℝ B ≤ D := Submodule.finrank_le B
  by_cases hpB : p ∈ B
  · have : B ⊔ ℝ ∙ p = B := sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hpB)
    rw [this]
    exact hdimBA
  have hC : finrank ℝ ↥(B ⊔ ℝ ∙ p) = finrank ℝ B + 1 := finrank_sup_span_singleton_of_notMem hpB
  have hCle : finrank ℝ ↥(B ⊔ ℝ ∙ p) ≤ D := Submodule.finrank_le _
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq B A
  have hmod' := Submodule.finrank_sup_add_finrank_inf_eq (B ⊔ ℝ ∙ p) A
  rw [sup_right_comm] at hmod'
  by_cases htop : B ⊔ A = ⊤
  · rw [htop, top_sup_eq, finrank_top] at hmod'
    rw [htop, finrank_top] at hmod
    omega
  · have hpBA : p ∉ B ⊔ A := by
      have h := hp ι Y' j hY'Z hdisj'
      rw [hY'j, hA'] at h
      exact h htop
    have hlt : finrank ℝ ↥(B ⊔ A) < D := Submodule.finrank_lt htop
    rw [finrank_sup_span_singleton_of_notMem hpBA] at hmod'
    omega

/-- A linearly independent finite set is fully independent. -/
theorem linearFullyIndependent_of_linearIndependent {n : ℕ} {v : Fin n → V}
    (hv : LinearIndependent ℝ v) : LinearFullyIndependent (univ.image v) := by
  classical
  unfold LinearFullyIndependent
  intro ι _ Y hY hdisj
  set D := finrank ℝ V
  have hle : ∀ i, finrank ℝ ↥(Submodule.span ℝ (Y i : Set V)) ≤ D :=
    fun i => Submodule.finrank_le _
  by_cases hsub : Subsingleton ι
  · by_cases hne : Nonempty ι
    · obtain ⟨a⟩ := hne
      have hinf : (⨅ i, Submodule.span ℝ (Y i : Set V)) = Submodule.span ℝ (Y a : Set V) :=
        le_antisymm (iInf_le _ a) (le_iInf fun i => Subsingleton.elim a i ▸ le_rfl)
      rw [hinf, Fintype.sum_subsingleton _ a]
      have := hle a
      omega
    · rw [not_nonempty_iff] at hne
      rw [iInf_of_empty, finrank_top]
      simp [D]
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨a, b, hab⟩ := exists_pair_ne ι
    have hpre : ∀ i, (Y i : Set V) = v '' (v ⁻¹' (Y i : Set V)) := fun i =>
      (Set.image_preimage_eq_of_subset fun x hx => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (hY i hx)
        exact ⟨k, rfl⟩).symm
    have hbot : (⨅ i, Submodule.span ℝ (Y i : Set V)) = ⊥ := by
      have hd : Disjoint (Submodule.span ℝ (Y a : Set V)) (Submodule.span ℝ (Y b : Set V)) := by
        rw [hpre a, hpre b]
        refine hv.disjoint_span_image ?_
        exact (Finset.disjoint_coe.2 (hdisj hab)).preimage v
      exact eq_bot_iff.2 ((le_inf (iInf_le _ a) (iInf_le _ b)).trans hd.eq_bot.le)
    rw [hbot, finrank_bot]
    have hcard : ∀ i, finrank ℝ ↥(Submodule.span ℝ (Y i : Set V)) ≤ (Y i).card :=
      fun i => finrank_span_finset_le_card _
    have hn : (Y a ∪ Y b).card ≤ D := by
      refine (card_le_card (union_subset (hY a) (hY b))).trans
        (card_image_le.trans ?_)
      simpa using hv.fintype_card_le_finrank
    rw [card_union_of_disjoint (hdisj hab)] at hn
    have h2 : (D - finrank ℝ ↥(Submodule.span ℝ (Y a : Set V))) +
        (D - finrank ℝ ↥(Submodule.span ℝ (Y b : Set V))) ≤
        ∑ i, (D - finrank ℝ ↥(Submodule.span ℝ (Y i : Set V))) := by
      have := Finset.sum_le_sum_of_subset
        (f := fun i => D - finrank ℝ ↥(Submodule.span ℝ (Y i : Set V))) (subset_univ {a, b})
      rwa [Finset.sum_pair hab] at this
    have := hcard a
    have := hcard b
    omega

/-- The subspaces `span(Y) + ⋂_{T ∈ 𝒯} span(T)` for `Y ⊆ Z` and a family `𝒯` of subsets of
`Z`; they include the subspaces of Lemma 1 of Doignon and Valette. -/
def dvSubspaces (Z : Finset V) : Finset (Submodule ℝ V) :=
  (Z.powerset ×ˢ Z.powerset.powerset).image fun YT =>
    Submodule.span ℝ (YT.1 : Set V) ⊔
      ⨅ (T : Finset V) (_ : T ∈ YT.2), Submodule.span ℝ (T : Set V)

omit [FiniteDimensional ℝ V] [DecidableEq V] in
theorem card_dvSubspaces_le (Z : Finset V) :
    (dvSubspaces Z).card ≤ 2 ^ Z.card * 2 ^ 2 ^ Z.card := by
  refine card_image_le.trans ?_
  rw [card_product, card_powerset, card_powerset, card_powerset]

omit [FiniteDimensional ℝ V] in
theorem mem_dvSubspaces {Z : Finset V} {ι : Type} [Fintype ι] (Y : ι → Finset V) (j : ι)
    (hY : ∀ i, Y i ⊆ Z) :
    Submodule.span ℝ (Y j : Set V) ⊔ (⨅ (i) (_ : i ≠ j), Submodule.span ℝ (Y i : Set V)) ∈
      dvSubspaces Z := by
  classical
  refine mem_image.2 ⟨(Y j, (univ.erase j).image Y), mem_product.2 ⟨mem_powerset.2 (hY j),
    mem_powerset.2 fun T hT => ?_⟩, ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hT
    exact mem_powerset.2 (hY i)
  · simp only
    congr 1
    rw [Finset.iInf_finset_image]
    simp

end Linear

/-! ### Lifts to `ℝ^{d+1}` -/

section Lift

variable {d : ℕ}

/-- The linear map `v ↦ (v, 0)`; its image is the hyperplane at infinity. -/
def infLift (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) where
  toFun v := Fin.snoc v 0
  map_add' v w := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  map_smul' c v := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

@[simp]
theorem infLift_last (v : Fin d → ℝ) : infLift d v (Fin.last d) = 0 := by
  simp [infLift]

@[simp]
theorem infLift_castSucc (v : Fin d → ℝ) (i : Fin d) : infLift d v i.castSucc = v i := by
  simp [infLift]

theorem infLift_injective : Function.Injective (infLift d) := fun v w h => by
  funext i
  simpa using congrFun h i.castSucc

@[simp]
theorem homLift_last (x : Fin d → ℝ) : homLift x (Fin.last d) = 1 := by
  simp [homLift]

theorem homLift_eq (x : Fin d → ℝ) :
    homLift x = infLift d x + Pi.single (Fin.last d) 1 := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp [homLift, Fin.castSucc_ne_last]

theorem homLift_injective : Function.Injective (homLift (d := d)) := fun x y h => by
  rw [homLift_eq, homLift_eq] at h
  exact infLift_injective (add_right_cancel h)

theorem homLift_add (v x : Fin d → ℝ) : homLift (v + x) = infLift d v + homLift x := by
  rw [homLift_eq, homLift_eq, map_add, add_assoc]

theorem sum_smul_homLift {ι : Type*} (s : Finset ι) (g : ι → ℝ) (p : ι → Fin d → ℝ) :
    ∑ i ∈ s, g i • homLift (p i) =
      infLift d (∑ i ∈ s, g i • p i) + (∑ i ∈ s, g i) • Pi.single (Fin.last d) 1 := by
  simp only [homLift_eq, smul_add, Finset.sum_add_distrib, map_sum, map_smul, Finset.sum_smul]

/-- The hyperplane at infinity `x_{d+1} = 0`. -/
theorem mem_range_infLift {w : Fin (d + 1) → ℝ} :
    w ∈ LinearMap.range (infLift d) ↔ w (Fin.last d) = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    exact infLift_last v
  · intro hw
    refine ⟨Fin.init w, ?_⟩
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [hw]
    · simp [Fin.init]

theorem finrank_range_infLift : finrank ℝ (LinearMap.range (infLift d)) = d := by
  rw [LinearMap.finrank_range_of_inj infLift_injective, Module.finrank_fin_fun]

/-- An affinely independent family has linearly independent lifts. -/
theorem linearIndependent_homLift {ι : Type*} {p : ι → Fin d → ℝ}
    (hp : AffineIndependent ℝ p) : LinearIndependent ℝ fun i => homLift (p i) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  rw [sum_smul_homLift] at hg
  have hsum : ∑ i ∈ s, g i = 0 := by
    have := congrFun hg (Fin.last d)
    simpa using this
  rw [hsum, zero_smul, add_zero, ← map_zero (infLift d)] at hg
  have hlin := infLift_injective hg
  exact hp s g hsum (by rw [Finset.weightedVSub_eq_linear_combination _ hsum]; exact hlin) i hi

/-- `x` lies in the affine hull of `S` if and only if `(x, 1)` lies in the projective hull. -/
theorem mem_affineSpan_iff_homLift_mem (S : Set (Fin d → ℝ)) (x : Fin d → ℝ) :
    x ∈ affineSpan ℝ S ↔ homLift x ∈ projectiveHull S := by
  constructor
  · intro hx
    rw [← Subtype.range_coe (s := S), mem_affineSpan_iff_eq_affineCombination] at hx
    obtain ⟨s, w, hw, rfl⟩ := hx
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
    have h := sum_smul_homLift s w (fun i : S => (i : Fin d → ℝ))
    rw [hw, one_smul, ← homLift_eq] at h
    rw [← h]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨i, i.2, rfl⟩
  · intro hx
    obtain ⟨t, hts, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun ℝ).1 hx
    have h := sum_smul_homLift univ c (fun i : t => (i : Fin d → ℝ))
    rw [hc] at h
    have hsum : ∑ i, c i = 1 := by
      have := congrFun h (Fin.last d)
      simpa using this.symm
    rw [hsum, one_smul, homLift_eq] at h
    have hx' := infLift_injective (add_right_cancel h)
    rw [hx', ← Finset.affineCombination_eq_linear_combination _ _ _ hsum]
    have := affineCombination_mem_affineSpan hsum (fun i : t => (i : Fin d → ℝ))
    refine affineSpan_mono ℝ ?_ this
    rintro _ ⟨i, rfl⟩
    exact hts i.2

/-- An affine subspace `A` that is the trace of a linear subspace `W` on the affine chart: if `A`
is nonempty, `dim A + 1 = dim W`. -/
theorem finrank_direction_add_one {A : AffineSubspace ℝ (Fin d → ℝ)}
    {W : Submodule ℝ (Fin (d + 1) → ℝ)} (hAW : ∀ x, x ∈ A ↔ homLift x ∈ W) {x₀ : Fin d → ℝ}
    (hx₀ : x₀ ∈ A) : finrank ℝ A.direction + 1 = finrank ℝ W := by
  have hx₀W := (hAW x₀).1 hx₀
  have hdir : A.direction = W.comap (infLift d) := by
    ext v
    rw [← AffineSubspace.vadd_mem_iff_mem_direction v hx₀, Submodule.mem_comap, hAW, vadd_eq_add,
      homLift_add]
    exact W.add_mem_iff_left hx₀W
  set H := LinearMap.range (infLift d)
  have hmap : finrank ℝ ↥(W.comap (infLift d)) = finrank ℝ ↥(H ⊓ W) := by
    rw [← Submodule.map_comap_eq]
    exact (Submodule.equivMapOfInjective _ infLift_injective _).finrank_eq
  have hsup : W ⊔ H = ⊤ := by
    refine eq_top_iff.2 fun w _ => Submodule.mem_sup.2 ⟨w (Fin.last d) • homLift x₀,
      W.smul_mem _ hx₀W, w - w (Fin.last d) • homLift x₀, mem_range_infLift.2 (by simp), ?_⟩
    abel
  have h := Submodule.finrank_sup_add_finrank_inf_eq W H
  rw [hsup, finrank_top, Module.finrank_fin_fun, finrank_range_infLift, inf_comm] at h
  rw [hdir, hmap]
  omega

/-- An affine subspace `A` that is the trace of a linear subspace `W` on the affine chart: if `A`
is empty, `W` lies in the hyperplane at infinity. -/
theorem le_range_infLift {A : AffineSubspace ℝ (Fin d → ℝ)}
    {W : Submodule ℝ (Fin (d + 1) → ℝ)} (hAW : ∀ x, x ∈ A ↔ homLift x ∈ W)
    (hA : ¬ (A : Set (Fin d → ℝ)).Nonempty) : W ≤ LinearMap.range (infLift d) := by
  intro w hw
  rw [mem_range_infLift]
  by_contra hc
  refine hA ⟨Fin.init ((w (Fin.last d))⁻¹ • w), (hAW _).2 ?_⟩
  have : homLift (Fin.init ((w (Fin.last d))⁻¹ • w)) = (w (Fin.last d))⁻¹ • w := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [inv_mul_cancel₀ hc]
    · simp [homLift, Fin.init]
  rw [this]
  exact W.smul_mem _ hw

theorem affDim_affineSpan (S : Set (Fin d → ℝ)) :
    affDim (affineSpan ℝ S) = projectiveDim (projectiveHull S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · have h1 : ¬ ((affineSpan ℝ (∅ : Set (Fin d → ℝ)) : AffineSubspace ℝ (Fin d → ℝ)) :
        Set (Fin d → ℝ)).Nonempty := by simp
    simp only [affDim, h1, ↓reduceIte, projectiveDim]
    rw [projectiveHull, Set.image_empty, Submodule.span_empty, finrank_bot]
    norm_num
  · have hA : x ∈ affineSpan ℝ S := subset_affineSpan ℝ S hx
    have hne : ((affineSpan ℝ S : AffineSubspace ℝ (Fin d → ℝ)) : Set (Fin d → ℝ)).Nonempty :=
      ⟨x, hA⟩
    simp only [affDim, hne, ↓reduceIte]
    rw [projectiveDim, ← finrank_direction_add_one (mem_affineSpan_iff_homLift_mem S) hA]
    push_cast
    ring

/-- The `d` points at infinity `(e_i, 0)`, spanning the hyperplane at infinity. -/
def infPts (d : ℕ) : Finset (Fin (d + 1) → ℝ) :=
  univ.image fun i : Fin d => infLift d (Pi.single i 1)

theorem card_infPts_le : (infPts d).card ≤ d := by
  refine card_image_le.trans ?_
  simp

theorem span_infPts : Submodule.span ℝ (infPts d : Set (Fin (d + 1) → ℝ)) =
    LinearMap.range (infLift d) := by
  rw [infPts, coe_image, coe_univ, Set.image_univ, Set.range_comp' (infLift d),
    Submodule.span_image, ← Submodule.map_top]
  congr 1
  refine Eq.trans ?_ (Pi.basisFun ℝ (Fin d)).span_eq
  congr 2
  funext i
  simp

theorem infPts_last {w : Fin (d + 1) → ℝ} (hw : w ∈ infPts d) : w (Fin.last d) = 0 := by
  obtain ⟨i, -, rfl⟩ := mem_image.1 hw
  exact infLift_last _

theorem linearFullyIndependent_infPts : LinearFullyIndependent (infPts d) := by
  have hv : LinearIndependent ℝ fun i : Fin d => infLift d (Pi.single i 1) := by
    have := (Pi.basisFun ℝ (Fin d)).linearIndependent.map' (infLift d)
      (LinearMap.ker_eq_bot.2 infLift_injective)
    simpa [Function.comp_def] using this
  exact linearFullyIndependent_of_linearIndependent hv

end Lift

/-! ### From the linear condition to Definition 10 -/

section Transfer

variable {d : ℕ}

theorem finrank_span_image_homLift (S : Finset (Fin d → ℝ)) :
    finrank ℝ ↥(Submodule.span ℝ
      ((S.image homLift : Finset (Fin (d + 1) → ℝ)) : Set (Fin (d + 1) → ℝ))) =
      finrank ℝ ↥(projectiveHull (S : Set (Fin d → ℝ))) := by
  rw [coe_image]
  rfl

theorem iInf_span_image_homLift {ι : Type*} (Q : ι → Finset (Fin d → ℝ)) :
    (⨅ i, Submodule.span ℝ
      (((Q i).image homLift : Finset (Fin (d + 1) → ℝ)) : Set (Fin (d + 1) → ℝ))) =
      ⨅ i, projectiveHull (Q i : Set (Fin d → ℝ)) := by
  simp only [coe_image]
  rfl

/-- If the lifts of `P` together with the points at infinity are fully independent, then `P` is
fully independent. -/
theorem fullyIndependent_of_linear {P : Finset (Fin d → ℝ)}
    (hP : LinearFullyIndependent (P.image homLift ∪ infPts d)) : FullyIndependent d P := by
  unfold FullyIndependent
  intro r _ Q hQ hdisj
  have h := hP (Fin r) (fun i => (Q i).image homLift)
    (fun i => subset_union_left.trans' (image_subset_image (hQ i)))
    (fun a b hab => Finset.disjoint_image homLift_injective |>.2 (hdisj hab))
  rw [iInf_span_image_homLift] at h
  simp only [finrank_span_image_homLift, Module.finrank_fin_fun] at h
  have hle : ∀ i, finrank ℝ ↥(projectiveHull (Q i : Set (Fin d → ℝ))) ≤ d + 1 := fun i =>
    (Submodule.finrank_le _).trans (by simp)
  have hσ : ∑ i, ((d : ℤ) - projectiveDim (projectiveHull (Q i : Set (Fin d → ℝ)))) =
      ((∑ i, (d + 1 - finrank ℝ ↥(projectiveHull (Q i : Set (Fin d → ℝ))))  : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hle i
    rw [projectiveDim]
    omega
  rw [hσ, projectiveDim, h]
  omega

/-- If the lifts of `P` together with the points at infinity are fully independent, then `P` is
in strong general position. -/
theorem strongGeneralPosition_of_linear {P : Finset (Fin d → ℝ)}
    (hP : LinearFullyIndependent (P.image homLift ∪ infPts d)) : StrongGeneralPosition d P := by
  classical
  unfold StrongGeneralPosition
  intro r _ Q hQ hdisj
  set A : AffineSubspace ℝ (Fin d → ℝ) := ⨅ i, affineSpan ℝ (Q i : Set (Fin d → ℝ)) with hAdef
  set W := ⨅ i, projectiveHull (Q i : Set (Fin d → ℝ)) with hWdef
  set f : Fin r → ℕ := fun i => finrank ℝ ↥(projectiveHull (Q i : Set (Fin d → ℝ))) with hf
  set σ := ∑ i, (d + 1 - f i) with hσdef
  have hle : ∀ i, f i ≤ d + 1 := fun i => (Submodule.finrank_le _).trans (by simp)
  have hdimW : finrank ℝ W = d + 1 - σ := by
    have h := hP (Fin r) (fun i => (Q i).image homLift)
      (fun i => subset_union_left.trans' (image_subset_image (hQ i)))
      (fun a b hab => Finset.disjoint_image homLift_injective |>.2 (hdisj hab))
    rw [iInf_span_image_homLift] at h
    simp only [finrank_span_image_homLift, Module.finrank_fin_fun] at h
    exact h
  -- the parts together with the points at infinity
  have hdimWH : finrank ℝ ↥(LinearMap.range (infLift d) ⊓ W) = d + 1 - (1 + σ) := by
    let Y : Option (Fin r) → Finset (Fin (d + 1) → ℝ) := fun o =>
      o.elim (infPts d) fun i => (Q i).image homLift
    have hYZ : ∀ o, Y o ⊆ P.image homLift ∪ infPts d := by
      rintro (_ | i)
      · exact subset_union_right
      · exact subset_union_left.trans' (image_subset_image (hQ i))
    have hinf : ∀ i, Disjoint (infPts d) ((Q i).image homLift) := by
      intro i
      refine Finset.disjoint_left.2 fun w hw hw' => ?_
      obtain ⟨x, -, rfl⟩ := mem_image.1 hw'
      simpa using infPts_last hw
    have hY : Pairwise (Disjoint on Y) := by
      rintro (_ | a) (_ | b) hab
      · exact absurd rfl hab
      · exact hinf b
      · exact (hinf a).symm
      · exact Finset.disjoint_image homLift_injective |>.2
          (hdisj fun h => hab (congrArg some h))
    have h := hP (Option (Fin r)) Y hYZ hY
    rw [iInf_option, Fintype.sum_option] at h
    replace h : finrank ℝ ↥(Submodule.span ℝ (infPts d : Set (Fin (d + 1) → ℝ)) ⊓
        ⨅ i, Submodule.span ℝ
          (((Q i).image homLift : Finset (Fin (d + 1) → ℝ)) : Set (Fin (d + 1) → ℝ))) =
        finrank ℝ (Fin (d + 1) → ℝ) - (finrank ℝ (Fin (d + 1) → ℝ) -
          finrank ℝ ↥(Submodule.span ℝ (infPts d : Set (Fin (d + 1) → ℝ))) +
          ∑ i, (finrank ℝ (Fin (d + 1) → ℝ) - finrank ℝ ↥(Submodule.span ℝ
            (((Q i).image homLift : Finset (Fin (d + 1) → ℝ)) : Set (Fin (d + 1) → ℝ))))) := h
    rw [iInf_span_image_homLift, span_infPts] at h
    simp only [finrank_span_image_homLift, finrank_range_infLift, Module.finrank_fin_fun,
      Nat.add_sub_cancel_left] at h
    exact h
  have hσ : ∑ i, ((d : ℤ) - affDim (affineSpan ℝ (Q i : Set (Fin d → ℝ)))) = (σ : ℤ) := by
    rw [hσdef, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hle i
    rw [affDim_affineSpan, projectiveDim]
    simp only [f] at this ⊢
    omega
  have hAW : ∀ x, x ∈ A ↔ homLift x ∈ W := by
    intro x
    rw [AffineSubspace.mem_iInf_iff, hWdef, Submodule.mem_iInf]
    exact forall_congr' fun i => mem_affineSpan_iff_homLift_mem _ x
  rw [hσ]
  by_cases hne : (A : Set (Fin d → ℝ)).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have h := finrank_direction_add_one hAW hx₀
    simp only [affDim, show (A : Set (Fin d → ℝ)).Nonempty from ⟨x₀, hx₀⟩, ↓reduceIte]
    omega
  · have hWH := le_range_infLift hAW hne
    rw [inf_eq_right.2 hWH] at hdimWH
    simp only [affDim, hne, ↓reduceIte]
    omega

end Transfer

/-! ### Theorem 11 -/

section Theorem

variable {d : ℕ}

open scoped Classical in
/-- A proper linear subspace of `ℝ^{d+1}` contains the lifts of at most `d` points of a set in
general position. -/
theorem card_filter_homLift_mem_le {X : Finset (Fin d → ℝ)}
    (hX : ∀ T ⊆ X, T.card ≤ d + 1 → AffineIndependent ℝ ((↑) : T → Fin d → ℝ))
    {W : Submodule ℝ (Fin (d + 1) → ℝ)} (hW : W ≠ ⊤) :
    (X.filter fun x => homLift x ∈ W).card ≤ d := by
  classical
  by_contra h
  push Not at h
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt h)
  have hli := linearIndependent_homLift (hX T (hT.trans (filter_subset _ _)) hTc.le)
  have : Nonempty T := by
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < T.card)
    exact ⟨⟨x, hx⟩⟩
  have htop := hli.span_eq_top_of_card_eq_finrank (by simp [hTc])
  refine hW (eq_top_iff.2 (htop ▸ Submodule.span_le.2 ?_))
  rintro _ ⟨x, rfl⟩
  exact (mem_filter.1 (hT x.2)).2

/-- Among more than `d · |S|` points in general position, some point has its lift outside every
proper member of `S`. -/
theorem exists_homLift_notMem {X : Finset (Fin d → ℝ)}
    (hX : ∀ T ⊆ X, T.card ≤ d + 1 → AffineIndependent ℝ ((↑) : T → Fin d → ℝ))
    (S : Finset (Submodule ℝ (Fin (d + 1) → ℝ))) (hS : d * S.card < X.card) :
    ∃ x ∈ X, ∀ W ∈ S, W ≠ ⊤ → homLift x ∉ W := by
  classical
  by_contra h
  push Not at h
  have hsub : X ⊆ (S.filter (· ≠ ⊤)).biUnion fun W => X.filter fun x => homLift x ∈ W := by
    intro x hx
    obtain ⟨W, hW, hWt, hxW⟩ := h x hx
    exact mem_biUnion.2 ⟨W, mem_filter.2 ⟨hW, hWt⟩, mem_filter.2 ⟨hx, hxW⟩⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  have h2 : ∑ W ∈ S.filter (· ≠ ⊤), (X.filter fun x => homLift x ∈ W).card ≤
      ∑ W ∈ S.filter (· ≠ ⊤), d :=
    sum_le_sum fun W hW => card_filter_homLift_mem_le hX (mem_filter.1 hW).2
  rw [sum_const, smul_eq_mul] at h2
  have h3 : (S.filter (· ≠ ⊤)).card * d ≤ d * S.card := by
    rw [mul_comm d]
    exact Nat.mul_le_mul_right _ (card_filter_le _ _)
  omega

/-- For every `n` there is `N` such that every set of at least `N` points in general position in
`ℝ^d` contains `n` points whose lifts, together with the points at infinity, are fully
independent. -/
theorem exists_subset_linearFullyIndependent (d n : ℕ) : ∃ N : ℕ, ∀ X : Finset (Fin d → ℝ),
    (∀ T ⊆ X, T.card ≤ d + 1 → AffineIndependent ℝ ((↑) : T → Fin d → ℝ)) → N ≤ X.card →
    ∃ P ⊆ X, P.card = n ∧ LinearFullyIndependent (P.image homLift ∪ infPts d) := by
  classical
  induction n with
  | zero =>
    exact ⟨0, fun X _ _ => ⟨∅, empty_subset _, card_empty, by
      simpa using linearFullyIndependent_infPts⟩⟩
  | succ n ih =>
    obtain ⟨N, hN⟩ := ih
    set K := 2 ^ (n + d) * 2 ^ 2 ^ (n + d)
    refine ⟨max N (n + d * K + 1), fun X hX hcard => ?_⟩
    obtain ⟨P, hPX, hPc, hP⟩ := hN X hX (le_of_max_le_left hcard)
    set Z := P.image homLift ∪ infPts d
    have hZc : Z.card ≤ n + d :=
      (card_union_le _ _).trans (add_le_add (card_image_le.trans hPc.le) card_infPts_le)
    have hK : (dvSubspaces Z).card ≤ K :=
      (card_dvSubspaces_le Z).trans (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hZc)
        (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hZc)))
    have hXP : d * (dvSubspaces Z).card < (X \ P).card := by
      rw [card_sdiff_of_subset hPX, hPc]
      have h1 := le_of_max_le_right hcard
      have h2 := Nat.mul_le_mul_left d hK
      omega
    obtain ⟨x, hx, hgood⟩ := exists_homLift_notMem
      (fun T hT hc => hX T (hT.trans sdiff_subset) hc) _ hXP
    obtain ⟨hxX, hxP⟩ := mem_sdiff.1 hx
    refine ⟨insert x P, insert_subset hxX hPX, by rw [card_insert_of_notMem hxP, hPc], ?_⟩
    rw [image_insert, insert_union]
    refine hP.insert fun ι _ Y j hY _ hne => hgood _ (mem_dvSubspaces Y j hY) hne

/-- Theorem 11 of arXiv:2205.04776: for all `n ≥ 1` and `d ≥ 1` there is `N ≥ 1` such that every
set of `N` points in general position in `ℝ^d` contains a subset of `n` points that is in strong
general position and fully independent. The statement holds for all `n` and `d`. -/
theorem exists_subset_strongGeneralPosition_fullyIndependent (d n : ℕ) :
    ∃ N ≥ 1, ∀ X : Finset (Fin d → ℝ), X.card = N →
      (∀ T ⊆ X, T.card ≤ d + 1 → AffineIndependent ℝ ((↑) : T → Fin d → ℝ)) →
      ∃ P ⊆ X, P.card = n ∧ StrongGeneralPosition d P ∧ FullyIndependent d P := by
  obtain ⟨N, hN⟩ := exists_subset_linearFullyIndependent d n
  refine ⟨max N 1, le_max_right _ _, fun X hXc hX => ?_⟩
  obtain ⟨P, hPX, hPc, hP⟩ := hN X hX (hXc ▸ le_max_left _ _)
  exact ⟨P, hPX, hPc, strongGeneralPosition_of_linear hP, fullyIndependent_of_linear hP⟩

end Theorem

end TopComb
