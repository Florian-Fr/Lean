module

public import TopComb.KTheory.ComplexProjective
public import TopComb.KTheory.Thom

@[expose] public section

/-!
# The Gysin sequence for a closed part of the sphere bundle of a line bundle

Let `P` be a line bundle over the compact Hausdorff space `X`. By the Gysin sequence, a class of
`K(X)` which vanishes on the sphere bundle `S(P)` is a multiple of `1 - [P]`. We need the same for a
closed subset `B` of `S(P)` which contains the restriction of `S(P)` to a closed subset `Y` of `X`,
if there is a map `θ` of `X` to `B ∪ D(P|Y)` whose composition with the projection to `X` is
homotopic to the identity, and if `K(X) → K(Y)` is surjective
(`TopComb.KTheory.exists_eq_mul_of_pull_eq_zero`). This is used for the skeletons of even dimension
of the lens spaces, G. E. Bredon, *Introduction to Compact Transformation Groups*, p. 357.

* `TopComb.KTheory.KRel.pull_injective_of_isClosedEmbedding`: excision for a closed embedding;
* `TopComb.KTheory.Proj.pull_discMap_thomClass`: the Thom class of the pull-back of a line bundle is
  the pull-back of the Thom class.
-/

noncomputable section

open Set Function Topology Matrix

namespace TopComb.KTheory

/-- **Excision for a closed embedding** `j : Y → X`: if `X` is the union of the image of `j` and the
closed set `A`, then `K(X, A) → K(Y, j⁻¹(A))` is injective. -/
theorem KRel.pull_injective_of_isClosedEmbedding {X Y : Type*} [TopologicalSpace X] [NormalSpace X]
    [TopologicalSpace Y] (j : C(Y, X)) (hj : IsClosedEmbedding j) {A : Set X} (hA : IsClosed A)
    (h : range j ∪ A = univ) {B : Set Y} (hB : ∀ y, y ∈ B ↔ j y ∈ A) :
    Injective (KRel.pull (A := A) (B := B) j fun y hy => (hB y).1 hy) := by
  let e := hj.isEmbedding.toHomeomorph
  let f : C(Y, range j) := e
  let g : C(range j, Y) := e.symm
  have hf : ∀ y ∈ B, f y ∈ (Subtype.val ⁻¹' A : Set (range j)) := fun y hy => (hB y).1 hy
  have hg : ∀ x ∈ (Subtype.val ⁻¹' A : Set (range j)), g x ∈ B := fun x hx => (hB _).2 (by
    have h1 : j (e.symm x) = x.1 := congrArg Subtype.val (e.apply_symm_apply x)
    change j (e.symm x) ∈ A
    rw [h1]
    exact hx)
  have h1 : KRel.pull (A := A) (B := B) j (fun y hy => (hB y).1 hy) =
      (KRel.pull f hf).comp (KRel.restr (range j) A) :=
    KRel.pull_comp (KRel.incl (range j)) (fun _ h => h) f hf
  rw [h1, AddMonoidHom.coe_comp]
  exact (KRel.pull_bijective_of_comp_eq_id hf hg (ContinuousMap.ext e.apply_symm_apply)
    (ContinuousMap.ext e.symm_apply_apply)).1.comp (KRel.restr_injective hj.isClosed_range hA h)

namespace Proj

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {N : ℕ} (P : Proj X N) (g : C(Y, X))

/-- The Thom class of the pull-back of a line bundle is the pull-back of the Thom class. -/
theorem pull_discMap_thomClass (hP : P.IsLine) :
    KRel.pull (P.discMap g) (fun _ h => h) (thomClass hP) = thomClass (IsLine.comp hP g) :=
  KRel.pull_cls _ _ _

end Proj

section Gysin

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
  [CompactSpace Y] [T2Space Y] {N : ℕ} {P : Proj X N}

/-- **The Gysin sequence for a closed part of a sphere bundle.** Let `P` be a line bundle over the
compact space `X`, let `g : Y → X` be an embedding for which `K(X) → K(Y)` is surjective, and let
`B` be a closed subset of `S(P)` which contains the restriction of `S(P)` to the image of `g`. If
there is a map `θ : X → D(P)` with values in the union of `B` and the restriction of `D(P)` to the
image of `g`, such that the composition of `θ` with the projection to `X` is homotopic to the
identity, then every class of `K(X)` which vanishes on `B` is a multiple of `1 - [P]`. -/
theorem exists_eq_mul_of_pull_eq_zero (hP : P.IsLine) (g : C(Y, X)) (hg : Injective g)
    (hs : Surjective (pull g)) {B : Set P.sphereBundle} (hB : IsClosed B)
    (hgB : ∀ s : P.sphereBundle, s.1.1 ∈ range g → s ∈ B) (θ : C(X, P.discBundle))
    (hθ : ∀ x, (θ x).1.1 ∈ range g ∨ ∃ s ∈ B, P.sphereToDisc s = θ x)
    (hh : (P.discProj.comp θ).Homotopic (.id X)) {x : K X}
    (hx : pull (P.sphereProj.comp ⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)) x = 0) :
    ∃ a : K X, x = a * (1 - P.toK) := by
  -- the space `M = B ∪ D(P|Y)` and its closed subset `A = B`
  let D' : Set P.discBundle := {d | d.1.1 ∈ range g}
  let B' : Set P.discBundle := P.sphereToDisc '' B
  have hB' : IsClosed B' := (hB.isCompact.image P.sphereToDisc.continuous).isClosed
  have hD' : IsClosed D' :=
    (isCompact_range g.continuous).isClosed.preimage P.discProj.continuous
  let M : Set P.discBundle := B' ∪ D'
  have : CompactSpace M := isCompact_iff_compactSpace.1 (hB'.union hD').isCompact
  let A : Set M := Subtype.val ⁻¹' B'
  have hA : IsClosed A := hB'.preimage continuous_subtype_val
  let i : C(M, P.discBundle) := ⟨Subtype.val, continuous_subtype_val⟩
  let π : C(M, X) := P.discProj.comp i
  have hiA : ∀ m ∈ A, i m ∈ P.discRel := by
    rintro ⟨_, _⟩ ⟨s, -, rfl⟩
    exact s.2
  -- the closed embedding of `D(P|Y)`
  let j : C((P.comp g).discBundle, M) :=
    ⟨fun d => ⟨P.discMap g d, .inr ⟨d.1.1, rfl⟩⟩, (P.discMap g).continuous.subtype_mk _⟩
  have hj : IsClosedEmbedding j := j.continuous.isClosedEmbedding fun d d' h => by
    have h1 : ((g d.1.1, d.1.2) : X × _) = (g d'.1.1, d'.1.2) :=
      congrArg (fun m : M => m.1.1) h
    have h2 : d.1.2 = d'.1.2 := (Prod.ext_iff.1 h1).2
    exact Subtype.ext (Prod.ext (hg (congrArg Prod.fst h1)) h2)
  have hjM : range j ∪ A = univ := eq_univ_of_forall fun m => by
    rcases m.2 with h | ⟨y, hy⟩
    · exact .inr h
    · refine .inl ⟨⟨(y, m.1.1.2), ?_⟩, ?_⟩
      · have h := m.1.2
        change P (g y) *ᵥ _ = _ ∧ _
        rw [hy]
        exact h
      · exact Subtype.ext (Subtype.ext (Prod.ext hy rfl))
  have hjA : ∀ d, d ∈ (P.comp g).discRel ↔ j d ∈ A := fun d => by
    constructor
    · intro h
      exact ⟨⟨(g d.1.1, d.1.2), h⟩, hgB _ ⟨d.1.1, rfl⟩, rfl⟩
    · intro h
      exact hiA _ h
  -- a relative class
  have h0 : pull (KRel.incl A) (pull π x) = 0 := by
    let r : C(B, A) := ⟨fun s => ⟨⟨P.sphereToDisc s, .inl ⟨s, s.2, rfl⟩⟩, ⟨s, s.2, rfl⟩⟩,
      ((P.sphereToDisc.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩
    have hr : Bijective r := by
      constructor
      · intro s s' h
        have h1 : P.sphereToDisc s = P.sphereToDisc s' := congrArg (fun a : A => a.1.1) h
        exact Subtype.ext (Subtype.ext (congrArg (fun d : P.discBundle => d.1) h1))
      · rintro ⟨m, hm⟩
        obtain ⟨s, hs, hsm⟩ := id hm
        exact ⟨⟨s, hs⟩, Subtype.ext (Subtype.ext hsm)⟩
    have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
    let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective r hr) r.continuous
    let e' : C(A, B) := e.symm
    have h2 : π.comp (KRel.incl A) =
        (P.sphereProj.comp ⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)).comp e' := by
      ext a
      obtain ⟨s, rfl⟩ := hr.2 a
      have h3 : e' (r s) = s := e.symm_apply_apply s
      change _ = P.sphereProj (e' (r s)).1
      rw [h3]
      rfl
    rw [← RingHom.comp_apply, ← pull_comp, h2, pull_comp, RingHom.comp_apply, hx, map_zero]
  obtain ⟨y, hy⟩ := KRel.exists_toK_eq h0
  obtain ⟨b, hb⟩ := exists_eq_smul_thomClass (Proj.IsLine.comp hP g)
    (KRel.pull j (fun d h => (hjA d).1 h) y)
  obtain ⟨a, rfl⟩ := hs b
  let l : KRel M A := KRel.pull i hiA (thomClass hP)
  have hl : KRel.pull j (fun d h => (hjA d).1 h) l = thomClass (Proj.IsLine.comp hP g) := by
    rw [← P.pull_discMap_thomClass g hP]
    exact (DFunLike.congr_fun (KRel.pull_comp i hiA j fun d h => (hjA d).1 h) (thomClass hP)).symm
  have hyl : y = pull π a • l := by
    refine KRel.pull_injective_of_isClosedEmbedding j hj hA hjM hjA ?_
    rw [hb, KRel.pull_smul, hl, ← RingHom.comp_apply, ← RingHom.comp_apply, ← pull_comp,
      ← pull_comp]
    rfl
  have hlK : KRel.toK l = pull π (1 - P.toK) := by
    rw [KRel.toK_pull, ← P.pull_discProj_toKZero, toKZero_thomClass, ← RingHom.comp_apply,
      ← pull_comp]
  have hM : pull π x = pull π (a * (1 - P.toK)) := by
    rw [← hy, hyl, KRel.toK_smul, hlK, map_mul]
  -- the map `θ`
  let θ' : C(X, M) := ⟨fun x => ⟨θ x, (hθ x).symm⟩, θ.continuous.subtype_mk _⟩
  have hθ' : (pull θ').comp (pull π) = RingHom.id (K X) := by
    rw [← pull_comp, ← pull_id]
    exact pull_eq_of_homotopic hh
  refine ⟨a, ?_⟩
  have h5 := congrArg (pull θ') hM
  rwa [← RingHom.comp_apply, ← RingHom.comp_apply, hθ', RingHom.id_apply, RingHom.id_apply] at h5

end Gysin

end TopComb.KTheory
