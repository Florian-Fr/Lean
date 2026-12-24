module

public import PaperLib.Topology.Dimension.ZeroDimensional
public import TopComb.Dimension.RetractExtension
public import TopComb.Dimension.Sphere
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.FixedInclusion

/-!
# Closed subspaces of homotopy spheres of the same dimension

Let `A` be a paracompact Hausdorff space of covering dimension at most `m` which has the homotopy
type of the sphere `S^m`.

* `HomotopySphere.exists_homotopyEquiv_subtypeVal`: if a closed subspace `P` of `A` has the homotopy
  type of `S^m`, the inclusion `P ⊆ A` is a homotopy equivalence;
* `HomotopySphere.lt_of_inter`: if closed subspaces `P` and `Q` of `A` have the homotopy type of
  `S^m` and `P ∩ Q` the homotopy type of `S^{r - 1}`, then `m < r`.

These are the topological statements in the proofs of T. tom Dieck, *Transformation Groups*,
II (10.12) and (10.13), pp. 171–172 (due to E. Laitinen). Cells are not used: maps into spheres are
extended by means of the covering dimension.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval
open ContinuousMap (HomotopyEquiv)

namespace TopComb.HomotopySphere

variable {A : Type} [TopologicalSpace A] {m r : ℕ}

/-- **Zero-dimensional homotopy `0`-spheres**: a Hausdorff space of covering dimension zero and of
the homotopy type of `S⁰` is a discrete space with two points. -/
theorem HasIndex.exists_equiv_bool [T2Space A] (hA : HasIndex A 1)
    (hd : HasCoveringDimLE A 0) : Nonempty (A ≃ Bool) ∧ DiscreteTopology A := by
  have hu := hasCoveringDimLE_zero_iff_ultranormalSpace.1 hd
  -- homotopic maps into `A` are equal
  have hc {S : Type} [TopologicalSpace S] {f g : C(S, A)} (h : f.Homotopic g) (x : S) :
      f x = g x := by
    obtain ⟨F⟩ := h
    by_contra hne
    obtain ⟨U, hU, h0, h1⟩ := hu.1 (isClosed_singleton (x := f x))
      (isClosed_singleton (x := g x)) (disjoint_singleton.2 hne)
    have h2 : IsClopen ((fun t : I => F (t, x)) ⁻¹' U) :=
      hU.preimage (F.continuous.comp (by fun_prop))
    rcases isClopen_iff.1 h2 with h3 | h3
    · have : (0 : I) ∈ (fun t : I => F (t, x)) ⁻¹' U := by
        change F (0, x) ∈ U
        rw [F.apply_zero]
        exact h0 rfl
      rw [h3] at this
      exact this
    · have : (1 : I) ∈ (fun t : I => F (t, x)) ⁻¹' U := h3 ▸ mem_univ _
      change F (1, x) ∈ U at this
      rw [F.apply_one] at this
      exact disjoint_left.1 h1 this rfl
  let e := hA.some.trans ConeCohomology.hasIndex_bool.some.symm
  have hl := hc e.left_inv
  have hr (b : Bool) : e (e.invFun b) = b := by
    obtain ⟨F⟩ := e.right_inv
    have h1 : (e.toFun.comp e.invFun) b = (ContinuousMap.id Bool) b := by
      rw [← F.apply_zero, ← F.apply_one]
      exact (F.continuous.comp (by fun_prop :
        Continuous fun t : I => (t, b))).isConst_of_preconnectedSpace _ _
    exact h1
  let h : A ≃ₜ Bool := ⟨⟨e, e.invFun, hl, hr⟩, e.toFun.continuous, e.invFun.continuous⟩
  exact ⟨⟨h.toEquiv⟩, h.symm.discreteTopology⟩

/-- The inclusion of a subspace. -/
def subtypeIncl (P : Set A) : C(P, A) := ⟨Subtype.val, continuous_subtype_val⟩

variable [ParacompactSpace A] [T2Space A] {P Q : Set A}

/-- **Extension of maps into spheres**: a map from a closed subspace of a paracompact Hausdorff
space of covering dimension at most `m` to the sphere `S^m` extends to the space. -/
theorem exists_extension_model (hd : HasCoveringDimLE A m) (hP : IsClosed P)
    (f : C(P, Model (m + 1))) : ∃ F : C(A, Model (m + 1)), ∀ x : P, F x = f x :=
  exists_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract hd
    (isEuclideanNeighborhoodRetract_sphere _ (by simp)) (isConnBelow_sphere_of_finrank (by simp))
    hP f

/-- **Closed subspaces of the same dimension.** Let `A` be a paracompact Hausdorff space of
covering dimension at most `m` and of the homotopy type of `S^m`. If a closed subspace `P` has the
homotopy type of `S^m`, the inclusion of `P` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_subtypeVal (hd : HasCoveringDimLE A m) (hA : HasIndex A (m + 1))
    (hP : IsClosed P) (hPi : HasIndex P (m + 1)) :
    ∃ e : HomotopyEquiv P A, e.toFun = subtypeIncl P := by
  rcases m with - | m
  · obtain ⟨⟨a⟩, h1⟩ := hA.exists_equiv_bool hd
    obtain ⟨⟨b⟩, h2⟩ := hPi.exists_equiv_bool (hP.hasCoveringDimLT hd)
    have := Finite.of_equiv _ a.symm
    have hb : Function.Bijective (subtypeIncl P) :=
      Function.Injective.bijective_of_nat_card_le Subtype.val_injective
        ((Nat.card_congr a).trans (Nat.card_congr b).symm).le
    exact ⟨(Homeomorph.mk (Equiv.ofBijective _ hb)).toHomotopyEquiv, rfl⟩
  · obtain ⟨r⟩ := hPi
    obtain ⟨F, hF⟩ := exists_extension_model hd hP r.toFun
    obtain ⟨e, he⟩ := exists_homotopyEquiv_of_comp
      (E := EuclideanSpace ℝ (Fin (m + 2))) (by simp) (subtypeIncl P) F ⟨r⟩ hA
      ⟨r, funext fun x => (hF x).symm⟩
    exact ⟨e, DFunLike.coe_injective he⟩

/-- **Intersections of closed subspaces of the same dimension.** Let `A` be a paracompact Hausdorff
space of covering dimension at most `m` and of the homotopy type of `S^m`. If closed subspaces `P`
and `Q` have the homotopy type of `S^m`, and if `P ∩ Q` has the homotopy type of `S^{r - 1}`, then
`m < r`. -/
theorem lt_of_inter (hd : HasCoveringDimLE A m) (hA : HasIndex A (m + 1)) (hP : IsClosed P)
    (hQ : IsClosed Q) (hPi : HasIndex P (m + 1)) (hQi : HasIndex Q (m + 1))
    (hr : HasIndex (P ∩ Q : Set A) r) : m < r := by
  classical
  by_contra! hlt
  obtain ⟨e⟩ := hPi
  -- the equivalence `P → S^m` is homotopic to a map which is constant on `P ∩ Q`
  let j : C((P ∩ Q : Set A), P) := ⟨inclusion inter_subset_left, continuous_inclusion _⟩
  obtain ⟨c, hc⟩ := hr.nullhomotopic (Nat.lt_succ_of_le hlt) (e.toFun.comp j)
  have hN : IsClosed (Subtype.val ⁻¹' (P ∩ Q) : Set P) :=
    (hP.inter hQ).preimage continuous_subtype_val
  let i : C((Subtype.val ⁻¹' (P ∩ Q) : Set P), (P ∩ Q : Set A)) :=
    ⟨fun x => ⟨x.1.1, x.2⟩, by fun_prop⟩
  have := hP.isClosedEmbedding_subtypeVal.paracompactSpace
  obtain ⟨f, K, hK⟩ :=
    HomotopyExtension.exists_homotopy_extension_of_isEuclideanNeighborhoodRetract
      (isEuclideanNeighborhoodRetract_sphere (EuclideanSpace ℝ (Fin (m + 1))) (by simp)) hN
      (hc.symm.comp (ContinuousMap.Homotopic.refl i)).some e.toFun fun _ => rfl
  have hfc (x : P) (hx : (x : A) ∈ Q) : f x = c := by
    have h1 := hK 0 ⟨x, x.2, hx⟩
    rwa [ContinuousMap.Homotopy.apply_zero, ContinuousMap.Homotopy.apply_zero] at h1
  -- glue with the constant map on `Q`
  let κ : A → Model (m + 1) := fun x => if hx : x ∈ P then f ⟨x, hx⟩ else c
  have hκP (x : P) : κ x = f x := dite_eq_left x.2
  have hκQ (x : A) (hx : x ∈ Q) : κ x = c := by
    by_cases hxP : x ∈ P
    · exact (dite_eq_left hxP).trans (hfc ⟨x, hxP⟩ hx)
    · exact dite_eq_right hxP
  have hκ : ContinuousOn κ (P ∪ Q) := by
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_const.congr hκQ) hP hQ
    rw [continuousOn_iff_continuous_domRestrict]
    exact f.continuous.congr fun x => (hκP x).symm
  obtain ⟨F, hF⟩ := exists_extension_model hd (hP.union hQ) ⟨_, hκ.domRestrict⟩
  have h1 : ∃ e : HomotopyEquiv A (Model (m + 1)), e.toFun = F := by
    refine Nerve.exists_homotopyEquiv_of_comp_right
      (exists_homotopyEquiv_subtypeVal hd hA hP ⟨e⟩) ?_
    obtain ⟨e', he'⟩ := Nerve.exists_homotopyEquiv_of_homotopic e f ⟨K⟩
    exact ⟨e', ContinuousMap.ext fun x => (congrFun he' x).trans
      ((hF ⟨x, .inl x.2⟩).trans (hκP x)).symm⟩
  obtain ⟨e₁, he₁⟩ := h1
  obtain ⟨e₂, he₂⟩ := exists_homotopyEquiv_subtypeVal hd hA hQ hQi
  refine HasIndex.not_homotopyEquiv_const (n := m) ⟨.refl _⟩ (e₂.trans e₁) (c := c) fun x => ?_
  change e₁.toFun (e₂.toFun x) = c
  rw [he₁, he₂]
  exact (hF ⟨x, .inr x.2⟩).trans (hκQ x x.2)

end TopComb.HomotopySphere
