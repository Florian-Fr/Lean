module

public import TopComb.EquivariantHomotopy.StableTheory.BlakersMassey

/-!
# tom Dieck, Chapter II, Section 2: attaching an `n`-connected pair

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, p. 105.

Lemma (2.3): if the pair `(X, A)` is `n`-connected and `A` is a deformation retract of a
neighbourhood in `X`, then for each pushout `Z` of `X ⊇ A → Y` the pair `(Z, Y)` is `n`-connected.
The pushout is the space `TopComb.AdjunctionSpace A f`. The book derives the lemma from the excision
theorem of Blakers and Massey; it is proved here in full.
-/

@[expose] public section

open Set Topology unitInterval TauCeti TopComb

namespace TomDieck

/-- **Lemma II(2.3)**, p. 105. Let `A` be a closed subset of `X` with an open neighbourhood `U` and
let `h : I × U → X` be a homotopy which begins with the inclusion, fixes the points of `A` and ends
with a map into `A`. If the pair `(X, A)` is `n`-connected, then for each map `f : A → Y` and the
pushout `Z = Y ∪_f X` the pair `(Z, Y)` is `n`-connected. -/
theorem lemma_II_2_3 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
    (hA : IsClosed A) (f : C(A, Y)) {U : Set X} (hU : IsOpen U) (hAU : A ⊆ U) (h : C(I × U, X))
    (h0 : ∀ x, h (0, x) = x) (hfix : ∀ t, ∀ x : U, (x : X) ∈ A → h (t, x) = x)
    (h1 : ∀ x, h (1, x) ∈ A) {n : ℕ} (hX : (ContinuousMap.subtypeVal A).IsNConnected n) :
    (⟨AdjunctionSpace.inr, AdjunctionSpace.continuous_inr⟩ :
      C(Y, AdjunctionSpace A f)).IsNConnected n := by
  classical
  let k : I × X → X := fun p ↦ if hp : p.2 ∈ U then h (p.1, ⟨p.2, hp⟩) else p.2
  have hk : ∀ t, ∀ x : U, k (t, x) = h (t, x) := fun t x ↦ dite_eq_left x.2
  have hkc : ContinuousOn k (univ ×ˢ U) := by
    rintro ⟨t, x⟩ ⟨-, hx⟩
    refine ContinuousAt.continuousWithinAt
      (((IsOpenEmbedding.id.prodMap hU.isOpenEmbedding_subtypeVal).continuousAt_iff
        (x := (t, ⟨x, hx⟩))).1 ?_)
    exact (h.continuous.congr fun p ↦ (hk p.1 p.2).symm).continuousAt
  refine isNConnected_adjunctionSpace_inr hA hU hAU hkc (fun x hx ↦ ?_) (fun t a ha ↦ ?_)
    (fun x hx ↦ ?_) hX
  · exact (hk 0 ⟨x, hx⟩).trans (h0 _)
  · exact (hk t ⟨a, hAU ha⟩).trans (hfix t _ ha)
  · exact (hk 1 ⟨x, hx⟩).symm ▸ h1 _

end TomDieck
