module

public import TopComb.Homology.ConeOnSubspace
public import TauCeti.Topology.Homotopy.Extension.Basic
import TauCeti.Topology.Homotopy.Extension.Collapse

@[expose] public section

/-!
# Collapsing the cone attached along a cofibration

Let `A` be a closed subset of a space `X` with the homotopy extension property, and let `Q` be `X`
with a cone attached along `A` (`TopComb.coneOnSubspace`).

* `TopComb.hasHomotopyExtensionProperty_closedCone`: the closed cone in `Q` has the homotopy
  extension property.
* `TopComb.coneCollapse`: the map from `Q` to the quotient of `X` by `A` that collapses the cone to
  a point. The quotient is given by any quotient map `p : X ⟶ Z` whose only nontrivial fibre is `A`.
* `TopComb.exists_homotopyEquiv_coneCollapse`: for nonempty `A` this map is a homotopy equivalence.

See A. Hatcher, *Algebraic Topology*, Proposition 0.17.
-/

noncomputable section

open Set Topology TauCeti
open scoped ContinuousMap unitInterval

universe u v

namespace TopComb

variable {X : Type u} [TopologicalSpace X] {A : Set X}

private theorem coneSlice_zero (s : I) (x : A) :
    ((ContinuousMap.const (I × A) s).prodMk (MappingCone.mkCyl (ContinuousMap.subtypeVal A)))
      (0, x) = (s, MappingCone.apex _) :=
  Prod.ext rfl (MappingCone.mkCyl_zero x)

/-- A retraction of `I × X` onto `0 × X ∪ I × A`, extended by the identity on the cone. -/
private def coneSlice (r : C(I × X, I × X)) (hr : ∀ p ∈ cylinderExtensionDomain A, r p = p)
    (s : I) :
    C(coneOnSubspace A, I × coneOnSubspace A) :=
  MappingCone.lift (s, MappingCone.apex _)
    ((ContinuousMap.const (I × A) s).prodMk (MappingCone.mkCyl _))
    ⟨fun x => ((r (s, x)).1, MappingCone.mkBase _ (r (s, x)).2), by fun_prop⟩
    (coneSlice_zero s)
    (fun a => by
      have h : r (s, (a : X)) = (s, (a : X)) := hr _
        (mem_cylinderExtensionDomain_of_mem a.2)
      change (s, MappingCone.mkCyl _ (1, a)) =
        ((r (s, (a : X))).1, MappingCone.mkBase _ (r (s, (a : X))).2)
      rw [h, MappingCone.mkCyl_one]
      rfl)

/-- If the closed subset `A` of `X` has the homotopy extension property, so does the closed cone in
the space obtained from `X` by attaching a cone along `A`. -/
theorem hasHomotopyExtensionProperty_closedCone (hA : IsClosed A)
    (h : HasHomotopyExtensionProperty A) : HasHomotopyExtensionProperty (closedCone A) := by
  obtain ⟨r, hr, hr'⟩ := h.exists_retraction
  have ha : ∀ s, coneSlice r hr' s (MappingCone.apex _) = (s, MappingCone.apex _) := fun s =>
    MappingCone.lift_apex _ _
  have hc : ∀ s p, coneSlice r hr' s (MappingCone.mkCyl _ p) = (s, MappingCone.mkCyl _ p) :=
    fun s p => MappingCone.lift_mkCyl _ _ p
  have hb : ∀ s x, coneSlice r hr' s (MappingCone.mkBase _ x) =
      ((r (s, x)).1, MappingCone.mkBase _ (r (s, x)).2) :=
    fun s x => MappingCone.lift_mkBase _ _ x
  let R : C(I × coneOnSubspace A, I × coneOnSubspace A) :=
    ⟨fun p => coneSlice r hr' p.1 p.2, MappingCone.continuous_prod_iff.2 ⟨by
      simp only [ha]
      fun_prop, by
      simp only [hc]
      fun_prop, by
      simp only [hb]
      have hrc : Continuous fun q : I × X => r (q.1, q.2) := r.continuous
      exact hrc.fst.prodMk ((MappingCone.mkBase _).continuous.comp hrc.snd)⟩⟩
  have hcl : IsClosed (closedCone A) := (isClosedEmbedding_closedConeIncl hA).isClosed_range
  refine hasHomotopyExtensionProperty_of_retraction hcl (r := R) ?_ ?_
  · rintro ⟨s, z⟩
    change coneSlice r hr' s z ∈ _
    induction z using MappingCone.ind with
    | hapex =>
      rw [ha]
      exact mem_cylinderExtensionDomain_of_mem apex_mem_closedCone
    | hcyl p =>
      rw [hc]
      exact mem_cylinderExtensionDomain_of_mem (mkCyl_mem_closedCone p)
    | hbase x =>
      rw [hb]
      exact mem_cylinderExtensionDomain_iff.2
        ((mem_cylinderExtensionDomain_iff.1 (hr (s, x))).imp id
          fun h => mkBase_mem_closedCone_iff.2 h)
  · rintro ⟨s, z⟩ hz
    change coneSlice r hr' s z = _
    induction z using MappingCone.ind with
    | hapex => rw [ha]
    | hcyl p => rw [hc]
    | hbase x =>
      have : r (s, x) = (s, x) := hr' _ (mem_cylinderExtensionDomain_iff.2
        ((mem_cylinderExtensionDomain_iff.1 hz).imp id fun h => mkBase_mem_closedCone_iff.1 h))
      rw [hb, this]

variable {Z : Type v} [TopologicalSpace Z]

/-- The map from `X` with a cone attached along the nonempty subset `A` to a quotient `Z` of `X` by
`A`, given by the quotient map `p` on `X` and constant on the cone. -/
def coneCollapse (p : C(X, Z)) (hp : ∀ x y, p x = p y ↔ x = y ∨ x ∈ A ∧ y ∈ A) (a₀ : A) :
    C(coneOnSubspace A, Z) :=
  MappingCone.lift (p a₀) (ContinuousMap.const _ (p a₀)) p (fun _ => rfl)
    fun a => (hp _ _).2 (Or.inr ⟨a₀.2, a.2⟩)

variable (p : C(X, Z)) (hp : ∀ x y, p x = p y ↔ x = y ∨ x ∈ A ∧ y ∈ A) (a₀ : A)

/-- The collapse is the quotient map on `X`. -/
theorem coneCollapse_mkBase (x : X) : coneCollapse p hp a₀ (MappingCone.mkBase _ x) = p x :=
  MappingCone.lift_mkBase _ _ x

/-- The collapse is constant on the cone. -/
theorem coneCollapse_of_mem {z : coneOnSubspace A} (hz : z ∈ closedCone A) :
    coneCollapse p hp a₀ z = p a₀ := by
  induction z using MappingCone.ind with
  | hapex => exact MappingCone.lift_apex _ _
  | hcyl q => exact MappingCone.lift_mkCyl _ _ q
  | hbase x =>
    rw [coneCollapse_mkBase]
    exact (hp _ _).2 (Or.inr ⟨mkBase_mem_closedCone_iff.1 hz, a₀.2⟩)

private theorem exists_mkBase_of_notMem {z : coneOnSubspace A} (hz : z ∉ closedCone A) :
    ∃ x ∉ A, MappingCone.mkBase _ x = z := by
  induction z using MappingCone.ind with
  | hapex => exact absurd apex_mem_closedCone hz
  | hcyl q => exact absurd (mkCyl_mem_closedCone q) hz
  | hbase x => exact ⟨x, fun hx => hz (mkBase_mem_closedCone_iff.2 hx), rfl⟩

/-- The only nontrivial fibre of the collapse is the closed cone. -/
theorem coneCollapse_eq_iff (z z' : coneOnSubspace A) :
    coneCollapse p hp a₀ z = coneCollapse p hp a₀ z' ↔
      z = z' ∨ z ∈ closedCone A ∧ z' ∈ closedCone A := by
  constructor
  · intro h
    by_cases hz : z ∈ closedCone A <;> by_cases hz' : z' ∈ closedCone A
    · exact Or.inr ⟨hz, hz'⟩
    · obtain ⟨x, hx, rfl⟩ := exists_mkBase_of_notMem hz'
      rw [coneCollapse_of_mem p hp a₀ hz, coneCollapse_mkBase, hp] at h
      obtain h | h := h
      · exact absurd (h ▸ a₀.2) hx
      · exact absurd h.2 hx
    · obtain ⟨x, hx, rfl⟩ := exists_mkBase_of_notMem hz
      rw [coneCollapse_of_mem p hp a₀ hz', coneCollapse_mkBase, hp] at h
      obtain h | h := h
      · exact absurd (h ▸ a₀.2) hx
      · exact absurd h.1 hx
    · obtain ⟨x, hx, rfl⟩ := exists_mkBase_of_notMem hz
      obtain ⟨y, hy, rfl⟩ := exists_mkBase_of_notMem hz'
      rw [coneCollapse_mkBase, coneCollapse_mkBase, hp] at h
      obtain rfl | h := h
      · exact Or.inl rfl
      · exact absurd h.1 hx
  · rintro (rfl | ⟨h, h'⟩)
    · rfl
    · rw [coneCollapse_of_mem p hp a₀ h, coneCollapse_of_mem p hp a₀ h']

/-- **Collapsing the attached cone.** Let `A` be a nonempty closed subset of `X` with the homotopy
extension property and `p : X ⟶ Z` a quotient map whose only nontrivial fibre is `A`, that is
`Z = X/A`. Then the map from `X` with a cone attached along `A` to `Z` that collapses the cone is a
homotopy equivalence. -/
theorem exists_homotopyEquiv_coneCollapse (hA : IsClosed A) (h : HasHomotopyExtensionProperty A)
    (hpq : IsQuotientMap p) : ∃ e : coneOnSubspace A ≃ₕ Z, e.toFun = coneCollapse p hp a₀ := by
  have := contractibleSpace_closedCone hA
  have hq : IsQuotientMap (coneCollapse p hp a₀) := by
    refine IsQuotientMap.of_comp (MappingCone.mkBase _).continuous
      (coneCollapse p hp a₀).continuous ?_
    have : coneCollapse p hp a₀ ∘ MappingCone.mkBase _ = p :=
      funext (coneCollapse_mkBase p hp a₀)
    rwa [this]
  refine ⟨(hasHomotopyExtensionProperty_closedCone hA h).collapseHomotopyEquiv hq
    (coneCollapse_eq_iff p hp a₀), ContinuousMap.ext fun z => ?_⟩
  exact HasHomotopyExtensionProperty.collapseHomotopyEquiv_apply _ hq _ z

end TopComb
