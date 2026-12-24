module

public import TopComb.EquivariantHomotopy.FamilyHomology.Additivity
public import TopComb.EquivariantHomotopy.RationalFamiliesLie.NumerableInduction
public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Endomorphisms of homology theories which are torsion on orbits

Let `h` be an additive equivariant homology theory for the topological group `G`, `D` a
multiplicative set of integers, and `t : h → h` an endomorphism such that `t² = n t` for some
`n ∈ D`. If `t` has values in the `D`-torsion on every `G`-space over `G/H`, for all `H ∈ 𝔉`, then
`t` has values in the `D`-torsion on every pair of `G`-spaces over an `𝔉`-numerable `G`-space
(`GHomologyTheory.Hom.IsTorsionOn.of_isFamilyNumerable`).

* `GHomologyTheory.Hom.IsTorsionOn t D P`: for all `q` and `x ∈ h_q(P)` there is `d ∈ D` with
  `d t(x) = 0`;
* `IsTorsionOn.pair`, `IsTorsionOn.space`: the passage between `(A, ∅)`, `(X, ∅)` and `(X, A)`. By
  exactness `t²` is torsion if `t` is torsion on the two neighbouring terms, and `t² = n t`;
* `isNumerablyLocal_isTorsionOn`: the property that `t` is torsion is numerably local.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function

namespace TopComb

open GTopPair

universe v u

namespace GHomologyTheory.Hom

variable {G : Type u} [Group G] [TopologicalSpace G] {h : GHomologyTheory.{v} G}

/-- The transformation `t` has values in the `D`-torsion on the pair `P`: for every `x ∈ h_q(P)`
there is `d ∈ D` with `d t(x) = 0`. -/
def IsTorsionOn {k : GHomologyTheory.{v} G} (t : Hom h k) (D : Submonoid ℤ) (P : GTopPair G) :
    Prop :=
  ∀ q (x : (h.h q).obj P), ∃ d ∈ D, d • (t.app q).app P x = 0

/-- The endomorphism `t` satisfies `t² = n t` for some `n ∈ D`. -/
def IsQuasiIdempotent (t : Hom h h) (D : Submonoid ℤ) : Prop :=
  ∃ n ∈ D, ∀ q P (x : (h.h q).obj P), (t.app q).app P ((t.app q).app P x) =
    n • (t.app q).app P x

variable {t : Hom h h} {D : Submonoid ℤ}

/-- `t` is `D`-torsion if `t²` is. -/
theorem IsQuasiIdempotent.isTorsionOn (ht : t.IsQuasiIdempotent D) {P : GTopPair G}
    (hP : ∀ q (x : (h.h q).obj P), ∃ d ∈ D, d • (t.app q).app P ((t.app q).app P x) = 0) :
    t.IsTorsionOn D P := by
  obtain ⟨n, hn, h1⟩ := ht
  intro q x
  obtain ⟨d, hd, h2⟩ := hP q x
  exact ⟨d * n, D.mul_mem hd hn, by rw [mul_smul, ← h1, h2]⟩

namespace IsTorsionOn

/-- If `t` is torsion on `Q` and `P` is a retract of `Q` up to `G`-homotopy, then `t` is torsion
on `P`. -/
theorem of_retract {P Q : GTopPair G} (hQ : t.IsTorsionOn D Q) (i : P ⟶ Q) (r : Q ⟶ P)
    (hr : GHomotopic (i ≫ r) (𝟙 P)) : t.IsTorsionOn D P := by
  intro q x
  obtain ⟨d, hd, h1⟩ := hQ q (h.map q i x)
  refine ⟨d, hd, ?_⟩
  have h2 := congrArg (h.map q r) h1
  rwa [map_zero, map_zsmul, ← t.app_map, h.map_map_of_gHomotopic q hr] at h2

/-- If `t` is torsion on `Q`, then on the image of `h_q(Q)` in `h_q(P)`. -/
theorem of_surjective {P Q : GTopPair G} (hQ : t.IsTorsionOn D Q) (f : Q ⟶ P)
    (hf : ∀ q, Surjective (h.map q f)) : t.IsTorsionOn D P := by
  intro q x
  obtain ⟨x, rfl⟩ := hf q x
  obtain ⟨d, hd, h1⟩ := hQ q x
  exact ⟨d, hd, by rw [t.app_map, ← map_zsmul, h1, map_zero]⟩

/-- Let `s : h → k` be torsion on `(A, ∅)` and `t : k → l` torsion on `(X, ∅)`. Then `t ∘ s` is
torsion on `(X, A)`. -/
theorem comp_pair {k l : GHomologyTheory.{v} G} {s : Hom h k} {t : Hom k l} {P : GTopPair G}
    (hA : s.IsTorsionOn D (ofSpace P.sub)) (hX : t.IsTorsionOn D (ofSpace P.carrier)) :
    (s.comp t).IsTorsionOn D P := by
  intro q x
  obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, (sub_add_cancel q 1).symm⟩
  obtain ⟨d, hd, h1⟩ := hA q (h.d q P x)
  have h2 : k.d q P (d • (s.app (q + 1)).app P x) = 0 := by
    rw [map_zsmul]
    exact (congrArg (d • ·) (ConcreteCategory.congr_hom (s.comm q P) x)).trans h1
  obtain ⟨z, hz⟩ := (k.exact_map_d q P _).1 h2
  obtain ⟨d', hd', h3⟩ := hX (q + 1) z
  refine ⟨d' * d, D.mul_mem hd' hd, ?_⟩
  change (d' * d) • (t.app (q + 1)).app P ((s.app (q + 1)).app P x) = 0
  rw [mul_smul, ← map_zsmul, ← hz, t.app_map, ← map_zsmul, h3, map_zero]

/-- Let `s : h → k` be torsion on `(X, A)` and `t : k → l` torsion on `(A, ∅)`. Then `t ∘ s` is
torsion on `(X, ∅)`. -/
theorem comp_space {k l : GHomologyTheory.{v} G} {s : Hom h k} {t : Hom k l} {P : GTopPair G}
    (hP : s.IsTorsionOn D P) (hA : t.IsTorsionOn D (ofSpace P.sub)) :
    (s.comp t).IsTorsionOn D (ofSpace P.carrier) := by
  intro q x
  obtain ⟨d, hd, h1⟩ := hP q (h.map q (toPair P) x)
  rw [s.app_map, ← map_zsmul] at h1
  obtain ⟨z, hz⟩ := (k.exact_map_map q P _).1 h1
  obtain ⟨d', hd', h3⟩ := hA q z
  refine ⟨d' * d, D.mul_mem hd' hd, ?_⟩
  change (d' * d) • (t.app q).app _ ((s.app q).app _ x) = 0
  rw [mul_smul, ← map_zsmul, ← hz, t.app_map, ← map_zsmul, h3, map_zero]

/-- Let `U`, `V` be open `G`-subspaces with `U ∪ V = X`. If `t` is torsion on `U`, on `V` and on
`U ∩ V`, then `t³` is torsion on `X`. -/
theorem comp_of_isOpen_union {X : Type u} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] {U V : SubMulAction G X} (hU : IsOpen (U : Set X))
    (hV : IsOpen (V : Set X)) (hUV : ∀ x, x ∈ U ∨ x ∈ V) (h₁ : t.IsTorsionOn D (ofSpace U))
    (h₂ : t.IsTorsionOn D (ofSpace V)) (h₃ : t.IsTorsionOn D (ofSpace (within U V).sub)) :
    ((t.comp t).comp t).IsTorsionOn D (ofSpace X) := by
  have hc : closure (U : Set X)ᶜ ⊆ interior V := by
    rw [hU.isClosed_compl.closure_eq, hV.interior_eq]
    exact fun x hx => (hUV x).resolve_left hx
  exact comp_space (P := ⟨X, V⟩) ((comp_pair (P := within U V) h₃ h₁).of_surjective
    (P := ⟨X, V⟩) (withinToPair U V) fun q => (h.excision q ⟨X, V⟩ U hc).2) h₂

variable (ht : t.IsQuasiIdempotent D)
include ht

/-- If `t` is torsion on `(A, ∅)` and on `(X, ∅)`, then on `(X, A)`. -/
theorem pair {P : GTopPair G} (hA : t.IsTorsionOn D (ofSpace P.sub))
    (hX : t.IsTorsionOn D (ofSpace P.carrier)) : t.IsTorsionOn D P :=
  ht.isTorsionOn (comp_pair hA hX)

/-- If `t` is torsion on `(A, ∅)` and on `(X, A)`, then on `(X, ∅)`. -/
theorem space {P : GTopPair G} (hA : t.IsTorsionOn D (ofSpace P.sub))
    (hP : t.IsTorsionOn D P) : t.IsTorsionOn D (ofSpace P.carrier) :=
  ht.isTorsionOn (comp_space hP hA)

/-- Two open `G`-subspaces `U`, `V` with `U ∪ V = X`. -/
theorem of_isOpen_union {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {U V : SubMulAction G X} (hU : IsOpen (U : Set X)) (hV : IsOpen (V : Set X))
    (hUV : ∀ x, x ∈ U ∨ x ∈ V) (h₁ : t.IsTorsionOn D (ofSpace U))
    (h₂ : t.IsTorsionOn D (ofSpace V)) (h₃ : t.IsTorsionOn D (ofSpace (within U V).sub)) :
    t.IsTorsionOn D (ofSpace X) := by
  have hc : closure (U : Set X)ᶜ ⊆ interior V := by
    rw [hU.isClosed_compl.closure_eq, hV.interior_eq]
    exact fun x hx => (hUV x).resolve_left hx
  exact space ht (P := ⟨X, V⟩) h₂
    ((pair ht (P := within U V) h₃ h₁).of_surjective (P := ⟨X, V⟩) (withinToPair U V)
      fun q => (h.excision q ⟨X, V⟩ U hc).2)

omit ht in
/-- Disjoint unions. -/
theorem sigma (hh : h.IsAdditive) {J : Type u} (X : J → Type u) [∀ j, TopologicalSpace (X j)]
    [∀ j, MulAction G (X j)] [∀ j, ContinuousSMul G (X j)]
    (hX : ∀ j, t.IsTorsionOn D (ofSpace (X j))) : t.IsTorsionOn D (sigmaSpace X) := by
  classical
  intro q x
  obtain ⟨x, rfl⟩ := (hh q J X).2 x
  induction x using DirectSum.induction_on with
  | zero => exact ⟨1, D.one_mem, by rw [map_zero, map_zero, smul_zero]⟩
  | of j x =>
    obtain ⟨d, hd, h1⟩ := hX j q x
    refine ⟨d, hd, ?_⟩
    rw [DirectSum.toAddMonoid_of]
    exact (congrArg (d • ·) (t.app_map q (sigmaIncl X j) x)).trans
      ((map_zsmul (h.map q (sigmaIncl X j)) d _).symm.trans
        ((congrArg (h.map q (sigmaIncl X j)) h1).trans (map_zero _)))
  | add x y hx hy =>
    obtain ⟨d, hd, h1⟩ := hx
    obtain ⟨d', hd', h2⟩ := hy
    refine ⟨d' * d, D.mul_mem hd' hd, ?_⟩
    rw [map_add, map_add, smul_add, mul_smul, h1, smul_zero, zero_add, mul_comm, mul_smul, h2,
      smul_zero]

/-- The property that `t` is torsion is numerably local. -/
theorem _root_.TopComb.GHomologyTheory.Hom.isNumerablyLocal_isTorsionOn (hh : h.IsAdditive) :
    IsNumerablyLocal fun (Y : Type u) [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] =>
      t.IsTorsionOn D (ofSpace Y) where
  of_retract i r hr hZ := hZ.of_retract (ofMap i) (ofMap r) (by
    rw [show ofMap i ≫ ofMap r = 𝟙 _ from hom_ext hr]
    exact .refl _)
  sigma X _ _ _ hX := sigma hh X hX
  of_isOpen_union hU hV hUV h₁ h₂ h₃ := of_isOpen_union ht hU hV hUV h₁ h₂ h₃

/-- **Torsion on numerable `G`-spaces.** Let `h` be an additive homology theory and `t` an
endomorphism of `h` with `t² = n t`, `n ∈ D`. If `t` is `D`-torsion on all `G`-spaces over `G/H`
for every `H ∈ 𝔉`, then `t` is `D`-torsion on all pairs of `G`-spaces over an `𝔉`-numerable
`G`-space. -/
theorem of_isFamilyNumerable (hh : h.IsAdditive) {𝔉 : Set (Subgroup G)} {X : Type u}
    [TopologicalSpace X] [MulAction G X] (hX : IsFamilyNumerable 𝔉 X)
    (ho : ∀ H ∈ 𝔉, ∀ (Y : Type u) [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y],
      EquivariantMap G Y (G ⧸ H) → t.IsTorsionOn D (ofSpace Y)) {P : GTopPair G}
    (f : EquivariantMap G P.carrier X) : t.IsTorsionOn D P :=
  have key := isPropOver_of_isFamilyNumerable (isNumerablyLocal_isTorsionOn ht hh) ho hX
  pair ht (key _ (f.comp (inclMap P.sub))) (key _ f)

end IsTorsionOn

end GHomologyTheory.Hom

end TopComb
