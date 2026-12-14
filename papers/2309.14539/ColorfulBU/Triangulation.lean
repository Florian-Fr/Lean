module

public import ColorfulBU.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import Mathlib.Order.Preorder.Finite

@[expose] public section

/-!
# Antipodal labels on centrally symmetric triangulations

A centrally symmetric triangulation is an abstract complex with a simplicial map inducing the
antipodal involution under a homeomorphism with a sphere. Barycentric interpolation of its signed
vertex labels gives the alternative of Theorem 3.1 of arXiv:2309.14539.
-/

noncomputable section

open Set Finset TopComb TopComb.Examples AbstractSimplicialComplex

attribute [local instance] Classical.decEq

namespace ColorfulBU

/-- A triangulation whose simplicial symmetry corresponds to the antipodal map of `Sᵈ`,
as in Section 2 of arXiv:2309.14539. -/
structure CSTriangulation (d : ℕ) (V : Type*) where
  K : AbstractSimplicialComplex V
  ι : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K.toPreAbstractSimplicialComplex
  h : K.Realization ≃ₜ Sphere d
  equivariant : ∀ x, h (ι.realizationMap x) = -h x

/-- A triangulation of a sphere has finitely many vertices. -/
theorem CSTriangulation.finite_vertices {d : ℕ} {V : Type*} (T : CSTriangulation d V) :
    Finite V := by
  let : CompactSpace T.K.Realization := T.h.symm.compactSpace
  exact (compactSpace_realization_iff_finite T.K).mp inferInstance

/-- The labels `±1, …, ±(d+1)`: index `i` represents absolute label `i.val + 1`,
and `true` denotes the positive sign. -/
abbrev SignedLabel (d : ℕ) := Fin (d + 1) × Bool

/-- Reverse the sign of a vertex label. -/
def flipLabel {d : ℕ} (a : SignedLabel d) : SignedLabel d := (a.1, !a.2)

/-- The real value of a sign. -/
def signValue (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem signValue_ne_zero (b : Bool) : signValue b ≠ 0 := by
  cases b <;> norm_num [signValue]

@[simp] theorem signValue_mul_self (b : Bool) : signValue b * signValue b = 1 := by
  cases b <;> norm_num [signValue]

@[simp] theorem flipLabel_flipLabel {d : ℕ} (a : SignedLabel d) :
    flipLabel (flipLabel a) = a := by
  simp [flipLabel]

@[simp] theorem flipLabel_ne_self {d : ℕ} (a : SignedLabel d) : flipLabel a ≠ a := by
  rcases a with ⟨i, b⟩
  cases b <;> simp [flipLabel]

/-- The coordinate vector associated to a signed label. -/
def labelValue {d : ℕ} (a : SignedLabel d) (i : Fin (d + 1)) : ℝ :=
  if a.1 = i then signValue a.2 else 0

@[simp] theorem labelValue_flip {d : ℕ} (a : SignedLabel d) (i : Fin (d + 1)) :
    labelValue (flipLabel a) i = -labelValue a i := by
  rcases a with ⟨j, b⟩
  by_cases hij : j = i <;> cases b <;> simp [labelValue, flipLabel, signValue, hij]

/-- Barycentric interpolation of signed vertex labels. -/
def labelInterpolation {d : ℕ} {V : Type*} {K : AbstractSimplicialComplex V}
    (ℓ : V → SignedLabel d) (x : K.Realization) (i : Fin (d + 1)) : ℝ :=
  x.1.sum fun v a => a * labelValue (ℓ v) i

private theorem continuous_labelInterpolation {d : ℕ} {V : Type*} [Finite V]
    {K : AbstractSimplicialComplex V} (ℓ : V → SignedLabel d) :
    Continuous (labelInterpolation (K := K) ℓ) := by
  let : Fintype V := Fintype.ofFinite V
  apply continuous_pi
  intro i
  have heq : (fun x : K.Realization => labelInterpolation ℓ x i) =
      fun x => ∑ v : V, x.1 v * labelValue (ℓ v) i := by
    funext x
    exact Finsupp.sum_fintype _ _ (fun _ => zero_mul _)
  rw [heq]
  exact continuous_finsetSum _ fun v _ =>
    ((continuous_apply v).comp (continuous_realization_coe K)).mul_const _

private theorem labelInterpolation_symmetry {d : ℕ} {V : Type*}
    (T : CSTriangulation d V) (ℓ : V → SignedLabel d)
    (hℓ : ∀ v, ℓ (T.ι v) = flipLabel (ℓ v)) (x : T.K.Realization) :
    labelInterpolation ℓ (T.ι.realizationMap x) = -labelInterpolation ℓ x := by
  funext i
  simp only [labelInterpolation, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _)
    (fun _ _ _ => add_mul _ _ _)]
  simp only [hℓ, labelValue_flip, mul_neg, Finsupp.sum, Pi.neg_apply,
    labelInterpolation, Finset.sum_neg_distrib]

/-- A face with two vertices whose labels are opposite. -/
def HasComplementaryEdge {d : ℕ} {V : Type*} (K : AbstractSimplicialComplex V)
    (ℓ : V → SignedLabel d) : Prop :=
  ∃ e ∈ K, e.card = 2 ∧ ∃ i, e.image ℓ = {(i, false), (i, true)}

private theorem complementaryEdge_of_pair {d : ℕ} {V : Type*}
    {K : AbstractSimplicialComplex V} {ℓ : V → SignedLabel d} {σ : Finset V}
    (hσ : σ ∈ K) {u v : V} (hu : u ∈ σ) (hv : v ∈ σ)
    (huv : ℓ u = flipLabel (ℓ v)) : HasComplementaryEdge K ℓ := by
  have hne : u ≠ v := by
    intro h
    subst v
    exact flipLabel_ne_self (ℓ u) huv.symm
  have hface : ({u, v} : Finset V) ∈ K :=
    K.isRelLowerSet_faces.mem_of_le hσ
      (by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hu hv)
      (by simp)
  refine ⟨{u, v}, hface, by simp [hne], (ℓ v).1, ?_⟩
  rcases heq : ℓ v with ⟨j, b⟩
  cases b <;> simp [Finset.image_insert, Finset.image_singleton, huv, heq, flipLabel,
    Finset.pair_comm]

private theorem labelValue_on_face {d : ℕ} {V : Type*}
    {K : AbstractSimplicialComplex V} {ℓ : V → SignedLabel d}
    (hno : ¬HasComplementaryEdge K ℓ) {σ : Finset V} (hσ : σ ∈ K)
    {u v : V} (hu : u ∈ σ) (hv : v ∈ σ) :
    signValue (ℓ v).2 * labelValue (ℓ u) (ℓ v).1 =
      if (ℓ u).1 = (ℓ v).1 then 1 else 0 := by
  by_cases hi : (ℓ u).1 = (ℓ v).1
  · have hb : (ℓ u).2 = (ℓ v).2 := by
      by_contra hb
      have hf : ℓ u = flipLabel (ℓ v) := by
        apply Prod.ext
        · exact hi
        · change (ℓ u).2 = !(ℓ v).2
          cases hu' : (ℓ u).2 <;> cases hv' : (ℓ v).2 <;> simp_all
      exact hno (complementaryEdge_of_pair hσ hu hv hf)
    simp [labelValue, hi, hb]
  · simp [labelValue, hi]

private theorem labelInterpolation_ne_zero {d : ℕ} {V : Type*}
    {K : AbstractSimplicialComplex V} {ℓ : V → SignedLabel d}
    (hno : ¬HasComplementaryEdge K ℓ) (x : K.Realization) : labelInterpolation ℓ x ≠ 0 := by
  have hface := support_mem K x
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hface).1
  have heq : signValue (ℓ v).2 * labelInterpolation ℓ x (ℓ v).1 =
      ∑ u ∈ x.1.support, if (ℓ u).1 = (ℓ v).1 then x.1 u else 0 := by
    unfold labelInterpolation Finsupp.sum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    have hl := labelValue_on_face hno hface hu hv
    rw [mul_left_comm, hl]
    split_ifs <;> simp
  have hpos : 0 < signValue (ℓ v).2 * labelInterpolation ℓ x (ℓ v).1 := by
    rw [heq]
    apply Finset.sum_pos'
    · intro u _
      split_ifs
      · exact Realization.nonneg K x u
      · exact le_rfl
    · exact ⟨v, hv, by simpa using Realization.pos_of_mem_support K x hv⟩
  intro hz
  simp [hz] at hpos

private theorem exists_label_of_interpolation_pos {d : ℕ} {V : Type*}
    {K : AbstractSimplicialComplex V} (ℓ : V → SignedLabel d) (x : K.Realization)
    (i : Fin (d + 1)) (b : Bool)
    (hpos : 0 < signValue b * labelInterpolation ℓ x i) :
    ∃ v ∈ x.1.support, ℓ v = (i, b) := by
  by_contra hn
  push Not at hn
  have hsum : signValue b * labelInterpolation ℓ x i ≤ 0 := by
    unfold labelInterpolation Finsupp.sum
    rw [Finset.mul_sum]
    apply Finset.sum_nonpos
    intro v hv
    have hnn := Realization.nonneg K x v
    by_cases hi : (ℓ v).1 = i
    · have hb : (ℓ v).2 ≠ b := fun hb => hn v hv (Prod.ext hi hb)
      cases heq : (ℓ v).2 <;> cases b <;>
        simp_all [labelValue, signValue]
    · simp [labelValue, hi]
  exact (not_lt_of_ge hsum) hpos

/-- Theorem 3.1 of arXiv:2309.14539: an antipodal labeling has a complementary edge or a
facet bearing any prescribed choice of one sign for each absolute label. -/
theorem theorem_3_1 {d : ℕ} {V : Type*} (T : CSTriangulation d V)
    (ℓ : V → SignedLabel d) (hℓ : ∀ v, ℓ (T.ι v) = flipLabel (ℓ v))
    (s : Fin (d + 1) → Bool) :
    HasComplementaryEdge T.K ℓ ∨
      ∃ σ : Finset V, Maximal (fun τ => τ ∈ T.K) σ ∧
        σ.image ℓ = Finset.univ.image (fun i => (i, s i)) := by
  classical
  by_cases hno : HasComplementaryEdge T.K ℓ
  · exact Or.inl hno
  right
  let : Finite V := T.finite_vertices
  let f : C(Sphere d, Fin (d + 1) → ℝ) :=
    ⟨fun x i => signValue (s i) * labelInterpolation ℓ (T.h.symm x) i,
      continuous_pi fun i => continuous_const.mul
        (((continuous_apply i).comp (continuous_labelInterpolation ℓ)).comp
          T.h.symm.continuous)⟩
  have hf : ∀ x, f (-x) = -f x := by
    intro x
    have hs : T.h.symm (-x) = T.ι.realizationMap (T.h.symm x) := by
      apply T.h.injective
      simp [T.equivariant]
    funext i
    change signValue (s i) * labelInterpolation ℓ (T.h.symm (-x)) i =
      -(signValue (s i) * labelInterpolation ℓ (T.h.symm x) i)
    rw [hs, labelInterpolation_symmetry T ℓ hℓ]
    simp
  obtain ⟨x, hx⟩ := theorem_2_1_c f hf
  have hx0 : f x 0 ≠ 0 := by
    intro hzero
    apply labelInterpolation_ne_zero hno (T.h.symm x)
    funext i
    have h : signValue (s i) * labelInterpolation ℓ (T.h.symm x) i = 0 :=
      (hx i 0).trans hzero
    exact (mul_eq_zero.mp h).resolve_left (signValue_ne_zero (s i))
  have hex : ∃ x : Sphere d, ∀ i, 0 < f x i := by
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · refine ⟨-x, fun i => ?_⟩
      have heq : f (-x) i = -f x 0 := by
        rw [hf, Pi.neg_apply, hx i 0]
      rw [heq]
      exact neg_pos.mpr hneg
    · exact ⟨x, fun i => by rw [hx i 0]; exact hpos⟩
  obtain ⟨z, hz⟩ := hex
  let y := T.h.symm z
  have hlabels : ∀ i, ∃ v ∈ y.1.support, ℓ v = (i, s i) := fun i =>
    exists_label_of_interpolation_pos ℓ y i (s i) (hz i)
  obtain ⟨σ, hsupp, hmax⟩ :=
    Finite.exists_le_maximal (p := fun τ : Finset V => τ ∈ T.K) (support_mem T.K y)
  refine ⟨σ, hmax, ?_⟩
  apply Finset.ext
  rintro ⟨i, b⟩
  constructor
  · intro ha
    obtain ⟨v, hv, hlabel⟩ := Finset.mem_image.mp ha
    obtain ⟨u, hu, hlabelu⟩ := hlabels i
    have hb : b = s i := by
      by_contra hb
      have hflip : ℓ v = flipLabel (ℓ u) := by
        rw [hlabel, hlabelu]
        cases b <;> cases hi : s i <;> simp_all [flipLabel]
      exact hno (complementaryEdge_of_pair hmax.1 hv (hsupp hu) hflip)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [hb]⟩
  · intro ha
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, hlabel⟩ := hlabels j
    exact Finset.mem_image.mpr ⟨v, hsupp hv, hlabel.trans hj⟩

end ColorfulBU
