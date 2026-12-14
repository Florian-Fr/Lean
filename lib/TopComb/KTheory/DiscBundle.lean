module

public import TopComb.KTheory.Excision
public import TopComb.KTheory.LineBundles

@[expose] public section

/-!
# K-theory of disc and sphere bundles

For a vector bundle `V` on a compact space `X`, given by a projection family `P`, let `D(V)` and
`S(V)` be its disc and sphere bundles (`TopComb.KTheory.Proj.discBundle`,
`TopComb.KTheory.Proj.sphereBundle`). The bundle projection `D(V) → X` is a homotopy equivalence
with inverse the zero section, so `K(D(V)) ≅ K(X)`, and the half-exactness of
`K(D(V), S(V)) → K(D(V)) → K(S(V))` (Atiyah, *K-Theory*, §2.4; Karoubi, *K-Theory*, II.3) becomes
the exactness of `K(D(V), S(V)) → K(X) → K(S(V))`, the first map being `K(D(V), S(V)) → K(D(V))`
followed by restriction to the zero section. The relative group is a `K(X)`-module through the
bundle projection, and the map to `K(X)` is `K(X)`-linear.

* `TopComb.KTheory.Proj.discRingEquiv`: `K(X) ≃+* K(D(V))`;
* `TopComb.KTheory.Proj.discRel`: the subset `S(V)` of `D(V)`, the pair `(D(V), S(V))`;
* `TopComb.KTheory.Proj.toKZero`: the homomorphism `K(D(V), S(V)) → K(X)`;
* `TopComb.KTheory.Proj.pull_sphereProj_eq_zero_iff`: the kernel of `K(X) → K(S(V))` is the
  range of `K(D(V), S(V)) → K(X)`;
* `TopComb.KTheory.Proj.toKZero_smul`: `K(X)`-linearity.
-/

noncomputable section

namespace TopComb.KTheory

open Set

namespace Proj

variable {X : Type*} [TopologicalSpace X] {N : ℕ}

/-- The sphere bundle `S(V)` as a subset of the disc bundle `D(V)`. -/
def discRel (P : Proj X N) : Set P.discBundle := Subtype.val ⁻¹' P.sphereBundle

theorem isClosed_discRel (P : Proj X N) : IsClosed P.discRel :=
  P.isClosed_sphereBundle.preimage continuous_subtype_val

/-- The identification of `S(V) ⊆ D(V)` with `S(V)`. -/
def discRelToSphere (P : Proj X N) : C(P.discRel, P.sphereBundle) :=
  ⟨fun p => ⟨p.1.1, p.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

/-- The identification of `S(V)` with `S(V) ⊆ D(V)`. -/
def sphereToDiscRel (P : Proj X N) : C(P.sphereBundle, P.discRel) :=
  ⟨fun p => ⟨P.sphereToDisc p, p.2⟩, P.sphereToDisc.continuous.subtype_mk _⟩

theorem sphereProj_comp_discRelToSphere (P : Proj X N) :
    P.sphereProj.comp P.discRelToSphere = P.discProj.comp (KRel.incl P.discRel) := rfl

theorem discProj_comp_incl_comp_sphereToDiscRel (P : Proj X N) :
    (P.discProj.comp (KRel.incl P.discRel)).comp P.sphereToDiscRel = P.sphereProj := rfl

theorem pull_zeroSection_comp_pull_discProj (P : Proj X N) :
    (pull P.zeroSection).comp (pull P.discProj) = RingHom.id (K X) := by
  rw [← pull_comp, discProj_comp_zeroSection, pull_id]

theorem pull_zeroSection_pull_discProj (P : Proj X N) (x : K X) :
    pull P.zeroSection (pull P.discProj x) = x :=
  RingHom.congr_fun P.pull_zeroSection_comp_pull_discProj x

/-- The homomorphism `K(D(V), S(V)) → K(D(V)) → K(X)`, restriction to the zero section. -/
def toKZero (P : Proj X N) : KRel P.discBundle P.discRel →+ K X :=
  (pull P.zeroSection).toAddMonoidHom.comp KRel.toK

theorem toKZero_apply (P : Proj X N) (y : KRel P.discBundle P.discRel) :
    P.toKZero y = pull P.zeroSection (KRel.toK y) := rfl

/-- `K(D(V), S(V)) → K(X)` is `K(X)`-linear, `K(X)` acting on `K(D(V), S(V))` through the bundle
projection. -/
theorem toKZero_smul (P : Proj X N) (a : K X) (y : KRel P.discBundle P.discRel) :
    P.toKZero (pull P.discProj a • y) = a * P.toKZero y := by
  rw [toKZero_apply, toKZero_apply, KRel.toK_smul, map_mul, pull_zeroSection_pull_discProj]

variable [CompactSpace X]

theorem pull_discProj_comp_pull_zeroSection (P : Proj X N) :
    (pull P.discProj).comp (pull P.zeroSection) = RingHom.id (K P.discBundle) := by
  rw [← pull_comp, ← pull_id]
  exact pull_eq_of_homotopic ⟨P.discContraction.symm⟩

/-- Homotopy invariance for the disc bundle: `K(X) ≃+* K(D(V))` by the bundle projection. -/
def discRingEquiv (P : Proj X N) : K X ≃+* K P.discBundle :=
  RingEquiv.ofRingHom (pull P.discProj) (pull P.zeroSection)
    P.pull_discProj_comp_pull_zeroSection P.pull_zeroSection_comp_pull_discProj

theorem discRingEquiv_apply (P : Proj X N) (x : K X) : P.discRingEquiv x = pull P.discProj x :=
  rfl

theorem discRingEquiv_symm_apply (P : Proj X N) (x : K P.discBundle) :
    P.discRingEquiv.symm x = pull P.zeroSection x := rfl

theorem pull_discProj_pull_zeroSection (P : Proj X N) (x : K P.discBundle) :
    pull P.discProj (pull P.zeroSection x) = x :=
  RingHom.congr_fun P.pull_discProj_comp_pull_zeroSection x

theorem pull_discProj_toKZero (P : Proj X N) (y : KRel P.discBundle P.discRel) :
    pull P.discProj (P.toKZero y) = KRel.toK y :=
  P.pull_discProj_pull_zeroSection _

/-- Half-exactness of `K(D(V), S(V)) → K(X) → K(S(V))`: a class on `X` vanishes on the sphere
bundle iff it comes from the relative group of the pair `(D(V), S(V))`. -/
theorem pull_sphereProj_eq_zero_iff (P : Proj X N) (x : K X) :
    pull P.sphereProj x = 0 ↔ ∃ y : KRel P.discBundle P.discRel, P.toKZero y = x := by
  have key : pull P.sphereProj x = 0 ↔ pull (KRel.incl P.discRel) (pull P.discProj x) = 0 := by
    constructor
    · intro h
      rw [← RingHom.comp_apply, ← pull_comp, ← sphereProj_comp_discRelToSphere, pull_comp,
        RingHom.comp_apply, h, map_zero]
    · intro h
      rw [← discProj_comp_incl_comp_sphereToDiscRel, pull_comp, RingHom.comp_apply, pull_comp,
        RingHom.comp_apply, h, map_zero]
  rw [key]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := KRel.exists_toK_eq h
    exact ⟨y, by rw [toKZero_apply, hy, pull_zeroSection_pull_discProj]⟩
  · rintro ⟨y, rfl⟩
    rw [pull_discProj_toKZero]
    exact KRel.pull_incl_toK y

/-- The range of `K(D(V), S(V)) → K(X)` is the kernel of `K(X) → K(S(V))`. -/
theorem range_toKZero (P : Proj X N) :
    P.toKZero.range = (pull P.sphereProj).toAddMonoidHom.ker := by
  ext x
  rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
  exact (P.pull_sphereProj_eq_zero_iff x).symm

end Proj

end TopComb.KTheory
