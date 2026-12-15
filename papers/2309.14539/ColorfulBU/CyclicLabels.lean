module

public import ColorfulBU.Basic
public import TopComb.Covering.JoinSpine
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import Mathlib.Order.Preorder.Finite

@[expose] public section

/-!
# `ℤ/p`-equivariant labels on triangulated spheres

Theorem 6.1 of arXiv:2309.14539 and the first claim of Remark 6.3. Vertices of a triangulation
`K` of `Sⁿ`, `n = (p − 1)d − 1`, with a simplicial `ℤ/p`-action, carry labels in `[d] × ℤ/p`,
equivariant for the translation of the second coordinate. Unless some face carries a whole orbit
`{j} × ℤ/p` of labels, the labels define a simplicial map to the join sphere
`J = (∂Δ_{p−1})^{*d}`, and its realization is an equivariant map `|K| → |J|`. Such a map meets
every open facet of `J` (lib `exists_support_eq_facet`, the simplicial Dold theorem in place of
the paper's Lemma 2.3); a maximal face of `K` containing a preimage point is labelled with the
facet.
-/

noncomputable section

open Finset TopComb TopComb.Examples AbstractSimplicialComplex TopComb.JoinSphere

attribute [local instance] Classical.decEq

namespace ColorfulBU

/-- A space homeomorphic to `Sⁿ` is `(n − 1)`-connected. -/
theorem isConnBelow_of_homeomorph_sphere {X : Type*} [TopologicalSpace X] {n : ℕ}
    (e : X ≃ₜ Sphere n) : TopologicalSpace.IsConnBelow n X := by
  rcases n with _ | k
  · have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    exact (TopologicalSpace.isConnBelow_zero X).mpr ⟨e.symm ⟨hne.some, hne.some_mem⟩⟩
  · have h : TopologicalSpace.IsNConnected k X :=
      (e.isNConnected_space_iff).mpr (TopologicalSpace.isNConnected_sphere k)
    rw [TopologicalSpace.isNConnected_iff] at h
    rw [TopologicalSpace.isConnBelow_iff]
    exact ⟨h.1, fun x m hm => h.2 m (Nat.lt_succ_iff.mp hm) x⟩

variable {p d : ℕ} [Fact p.Prime] {V : Type*}

/-- Some face carries the whole orbit `{j} × ℤ/p` of labels; such a face has `p` vertices. -/
def HasOrbitFace (K : AbstractSimplicialComplex V) (ℓ : V → Fin d × ZMod p) : Prop :=
  ∃ σ ∈ K, σ.card = p ∧ ∃ j, σ.image ℓ = Finset.univ.image fun t => (j, t)

theorem forall_exists_not_label {K : AbstractSimplicialComplex V} {ℓ : V → Fin d × ZMod p}
    (hA : ¬ HasOrbitFace K ℓ) {σ : Finset V} (hσ : σ ∈ K) (j : Fin d) :
    ∃ t, ∀ v ∈ σ, ℓ v ≠ (j, t) := by
  by_contra h
  push Not at h
  choose w hw hlab using h
  apply hA
  have hinj : Function.Injective w := fun a b hab =>
    (Prod.mk.inj ((hlab a).symm.trans ((congrArg ℓ hab).trans (hlab b)))).2
  refine ⟨Finset.univ.image w, K.isRelLowerSet_faces.mem_of_le hσ (fun v hv => ?_) (by simp), ?_,
    j, ?_⟩
  · obtain ⟨t, -, rfl⟩ := mem_image.mp hv
    exact hw t
  · rw [card_image_of_injective _ hinj, card_univ, ZMod.card]
  · rw [image_image]
    exact image_congr fun t _ => hlab t

/-- Labels as vertices of the join sphere. -/
def lab (ℓ : V → Fin d × ZMod p) (v : V) : Vert p d := ⟨(ℓ v).1, (ℓ v).2⟩

omit [Fact p.Prime] in
theorem mem_image_lab {ℓ : V → Fin d × ZMod p} {σ : Finset V} {a : Fin d × ZMod p} :
    (⟨a.1, a.2⟩ : Vert p d) ∈ σ.image (lab ℓ) ↔ a ∈ σ.image ℓ := by
  simp only [Finset.mem_image, lab]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
    exact Prod.ext h1 (eq_of_heq h2)
  · rintro rfl
    rfl

/-- Without a face carrying a whole orbit, the labels are a simplicial map to the join sphere. -/
def labelMap (K : AbstractSimplicialComplex V) (ℓ : V → Fin d × ZMod p)
    (hA : ¬ HasOrbitFace K ℓ) (m : ℕ) (hm : d * (p - 1) ≤ m + 1) :
    PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      (joinSphereCx p d m).toPreAbstractSimplicialComplex where
  toFun := lab ℓ
  map_face' σ hσ := by
    have hblk : ∀ j, ∃ t, (⟨j, t⟩ : Vert p d) ∉ σ.image (lab ℓ) := by
      intro j
      obtain ⟨t, ht⟩ := forall_exists_not_label hA hσ j
      refine ⟨t, fun h => ?_⟩
      obtain ⟨v, hv, hvl⟩ := Finset.mem_image.mp h
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp hvl
      exact ht v hv (Prod.ext h1 (eq_of_heq h2))
    show σ.image (lab ℓ) ∈ joinSphereCx p d m
    exact mem_joinSphereCx.mpr ⟨(K.isRelLowerSet_faces hσ).1.image _, hblk,
      (card_le_of_forall_exists_not_mem hblk).trans hm⟩

theorem labelMap_val (K : AbstractSimplicialComplex V) (ℓ : V → Fin d × ZMod p)
    (hA : ¬ HasOrbitFace K ℓ) (m : ℕ) (hm : d * (p - 1) ≤ m + 1) (x : K.Realization) :
    ((labelMap K ℓ hA m hm).realizationMap x).1 = Finsupp.mapDomain (lab ℓ) x.1 :=
  PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val _ x

/-- The realization of the label map is equivariant. -/
theorem labelMap_smul (K : AbstractSimplicialComplex V) [MulAction (Cyc p) V]
    [K.IsSimplicialAction (Cyc p)] (ℓ : V → Fin d × ZMod p)
    (hℓ : ∀ (c : ZMod p) v, ℓ (Multiplicative.ofAdd c • v) = ((ℓ v).1, c + (ℓ v).2))
    (hA : ¬ HasOrbitFace K ℓ) (m : ℕ) (hm : d * (p - 1) ≤ m + 1) (c : ZMod p)
    (x : K.Realization) :
    let _ := K.realizationMulAction (Cyc p)
    ((labelMap K ℓ hA m hm).realizationMap (Multiplicative.ofAdd c • x)).1 =
      Finsupp.mapDomain (trE c) ((labelMap K ℓ hA m hm).realizationMap x).1 := by
  intro _
  rw [labelMap_val, labelMap_val, realizationMulAction_smul_val, ← Finsupp.mapDomain_comp,
    ← Finsupp.mapDomain_comp]
  congr 1
  funext v
  simp only [Function.comp_apply, lab, hℓ, trE_apply]

/-- **Theorem 6.1** of arXiv:2309.14539. Let `K` triangulate `Sⁿ`, `n = (p − 1)d − 1`, with a
simplicial `ℤ/p`-action, and let `ℓ : V → [d] × ℤ/p` be equivariant. Then some face carries a
whole orbit `{j} × ℤ/p` of labels, or for every `s : [d] → ℤ/p` some facet is labelled exactly
`{(j, t) | t ≠ s j}`. -/
theorem theorem_6_1 [NeZero d] (K : AbstractSimplicialComplex V) [MulAction (Cyc p) V]
    [K.IsSimplicialAction (Cyc p)] (e : K.Realization ≃ₜ Sphere ((p - 1) * d - 1))
    (ℓ : V → Fin d × ZMod p)
    (hℓ : ∀ (c : ZMod p) v, ℓ (Multiplicative.ofAdd c • v) = ((ℓ v).1, c + (ℓ v).2))
    (s : Fin d → ZMod p) :
    HasOrbitFace K ℓ ∨
      ∃ σ : Finset V, Maximal (fun τ => τ ∈ K) σ ∧
        σ.image ℓ = Finset.univ.filter fun a => a.2 ≠ s a.1 := by
  by_cases hA : HasOrbitFace K ℓ
  · exact Or.inl hA
  right
  have : CompactSpace K.Realization := e.symm.compactSpace
  have : Finite V := (compactSpace_realization_iff_finite K).mp inferInstance
  let φ := labelMap K ℓ hA (d * (p - 1)) le_self_add
  let _ := K.realizationMulAction (Cyc p)
  have _ := K.continuousConstSMul_realization (Cyc p)
  have hX : TopologicalSpace.IsConnBelow (d * (p - 1) - 1) K.Realization := by
    rw [mul_comm]
    exact isConnBelow_of_homeomorph_sphere e
  obtain ⟨x, hx⟩ := exists_support_eq_facet hX φ.realizationMap φ.realizationMap.continuous
    (fun c x v => by
      rw [labelMap_smul K ℓ hℓ hA _ _ c x]
      have hv : v = trE c ⟨v.1, -c + v.2⟩ := by simp [trE_apply]
      conv_lhs => rw [hv]
      exact Finsupp.mapDomain_apply_of_injective (trE c).injective _ _) s
  have hfac : facet s ⊆ x.1.support.image (lab ℓ) := by
    intro u hu
    apply Finsupp.mapDomain_support
    rw [Finsupp.mem_support_iff, ← labelMap_val K ℓ hA _ le_self_add]
    exact (hx u).mpr (mem_facet.mp hu)
  obtain ⟨σ, hsupp, hmax⟩ :=
    Finite.exists_le_maximal (p := fun τ : Finset V => τ ∈ K) (support_mem K x)
  have hσJ : σ.image (lab ℓ) ∈ joinSphereCx p d (d * (p - 1)) := φ.map_face' hmax.1
  obtain ⟨t, ht⟩ := exists_subset_facet (mem_joinSphereCx.mp hσJ).2.1
  have hsub : facet s ⊆ σ.image (lab ℓ) := hfac.trans (image_subset_image hsupp)
  have hst : facet s = facet t :=
    eq_of_subset_of_card_le (hsub.trans ht) (by rw [card_facet, card_facet])
  have himg : σ.image (lab ℓ) = facet s := le_antisymm (hst ▸ ht) hsub
  refine ⟨σ, hmax, ?_⟩
  ext a
  rw [← mem_image_lab, himg, mem_facet, mem_filter]
  simp

/-- **Remark 6.3**, first claim: on a triangulated `S^{(p − 1)d}` with a simplicial `ℤ/p`-action,
every equivariant labelling has a face carrying a whole orbit `{j} × ℤ/p`. -/
theorem remark_6_3_labels [NeZero d] (K : AbstractSimplicialComplex V) [MulAction (Cyc p) V]
    [K.IsSimplicialAction (Cyc p)] (e : K.Realization ≃ₜ Sphere ((p - 1) * d))
    (ℓ : V → Fin d × ZMod p)
    (hℓ : ∀ (c : ZMod p) v, ℓ (Multiplicative.ofAdd c • v) = ((ℓ v).1, c + (ℓ v).2)) :
    HasOrbitFace K ℓ := by
  by_contra hA
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hpos : 0 < d * (p - 1) := Nat.mul_pos (by omega) (by omega)
  let m := d * (p - 1) - 1
  have hm : d * (p - 1) ≤ m + 1 := by omega
  let φ := labelMap K ℓ hA m hm
  let _ := K.realizationMulAction (Cyc p)
  have _ := K.continuousConstSMul_realization (Cyc p)
  let _ := (joinSphereCx p d m).realizationMulAction (Cyc p)
  have hX : TopologicalSpace.IsConnBelow (m + 1) K.Realization := by
    have : m + 1 = (p - 1) * d := by rw [mul_comm]; omega
    rw [this]
    exact isConnBelow_of_homeomorph_sphere e
  have heq : ∀ (g : Cyc p) (x : K.Realization),
      φ.realizationMap (g • x) = g • φ.realizationMap x := by
    intro g x
    apply Subtype.ext
    rw [realizationMulAction_smul_val]
    have := labelMap_smul K ℓ hℓ hA m hm (Multiplicative.toAdd g) x
    rw [ofAdd_toAdd] at this
    exact this
  exact (isEmpty_equivariantMap_realization (joinSphereCx p d m) hX joinSphereCx_isFreeAction
    dimension_joinSphereCx_le).false ⟨φ.realizationMap, heq⟩

end ColorfulBU
