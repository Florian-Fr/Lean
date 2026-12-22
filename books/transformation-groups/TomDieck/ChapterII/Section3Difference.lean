module

public import TopComb.GCW.DifferenceSuspension
public import TopComb.GCW.DifferencePrimary

/-!
# Chapter II, Section 3. Difference cochains and the primary obstruction

T. tom Dieck, *Transformation Groups*, pp. 115–119. We use a discrete group and
integral homology coefficients `Hₙ(Y; ℤ)`, as in the obstruction cochain of (3.11).
The difference cochain takes a specified homotopy on the lower skeleton. With
`∂z = [1] - [0]`, the negative pullback of the cylinder obstruction gives the
order of subtraction printed in (3.14).

The results for (3.10) include naturality, vanishing on the image and the converse
when the cellular boundary in degree n+1 vanishes. For (3.13) we prove the
identities. Realization of arbitrary cochains and the general converse in (3.10)
remain open. The extension results in (3.15) use free relative cells.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open CategoryTheory TopComb TopComb.RelGCWComplex unitInterval

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{0, 0} G C D) {Y : Type} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {n : ℕ}

/-- **Theorem II(3.10), well-definedness.** A homotopy between the restrictions to
the lower skeleton gives equal obstruction classes. -/
theorem theorem_II_3_10_wellDefined {a b : SkeletonGMap K (Y := Y) n}
    (k : a.BelowHomotopy b) : K.obstructionClass ℤ a = K.obstructionClass ℤ b :=
  K.obstructionClass_eq_of_belowHomotopy ℤ k

/-- **Theorem II(3.10), vanishing on the image.** The obstruction of a restriction
from the next skeleton vanishes in equivariant cellular cohomology. -/
theorem theorem_II_3_10_restrict (b : SkeletonGMap K (Y := Y) (n + 1)) :
    K.obstructionOnImage ℤ Y n (K.restrictClass b) = 0 :=
  K.obstructionOnImage_restrict ℤ b

/-- **Theorem II(3.10), naturality in the source.** -/
theorem theorem_II_3_10_precomp {X' : Type} [TopologicalSpace X'] [T2Space X']
    [MulAction G X'] [ContinuousSMul G X'] {C' D' : Set X'} {K' : RelGCWComplex G C' D'}
    (a : SkeletonGMap K (Y := Y) n) (f : CellularGMap K' K) :
    cellularCohomologyMap ℤ f (homologyRep G ℤ Y n) (n + 1) (K.obstructionClass ℤ a) =
      K'.obstructionClass ℤ (a.precomp f) :=
  K.obstructionClass_precomp ℤ a f

/-- **Theorem II(3.10), naturality in the target.** -/
theorem theorem_II_3_10_postcomp {Y' : Type} [TopologicalSpace Y'] [MulAction G Y']
    [ContinuousSMul G Y'] (a : SkeletonGMap K (Y := Y) n)
    (k : C(Y, Y')) (hk : ∀ (g : G) y, k (g • y) = g • k y) :
    K.obstructionCoefficientMap ℤ k hk n (K.obstructionClass ℤ a) =
      K.obstructionClass ℤ (SkeletonGMap.postcomp K a k hk) :=
  K.obstructionClass_postcomp ℤ a k hk

/-- **Theorem II(3.10), exactness with zero cellular boundary.** For `n = m + 2`,
assume the target is (n−1)-connected and the (n+1)-cells are free. If the cellular
boundary out of degree n+1 is zero, vanishing of the class suffices for extension. -/
theorem theorem_II_3_10_exact_of_d_eq_zero {m : ℕ} {y₀ : Y}
    (hY : ∀ i < m + 2, Subsingleton (HomotopyGroup (Fin i) Y y₀))
    (hfree : ∀ j, K.isotropy (m + 3) j = ⊥)
    (hd : (K.cellularChains ℤ).d (m + 3) (m + 2) = 0)
    (q : K.RestrictionImage Y (m + 2)) :
    K.obstructionOnImage ℤ Y (m + 2) q = 0 ↔
      ∃ b : SkeletonGMap K (Y := Y) (m + 3), K.restrictClass b = q :=
  K.obstructionOnImage_exact_of_d_eq_zero hY hfree hd q

section Difference

open SkeletonGMap.BelowHomotopy

variable {a b c : SkeletonGMap K (Y := Y) n}

/-- **Difference cochain, p. 117.** For the cylinder map with the prescribed ends
and sides the signed pullback along cellular suspension gives the difference. -/
theorem difference_II_3_suspension (k : a.BelowHomotopy b)
    (h : SkeletonGMap K.cylinder (Y := Y) n)
    (he : letI := K.toRelCWComplex
          letI := K.cylinder.toRelCWComplex
          k.IsBoundary (TopPair.Hom.snd (K.suspPairMap n) ≫ h.top)) :
    k.difference ℤ =
      -((K.cellularSuspensionIso ℤ n).hom ≫ K.cylinder.obstructionCochain ℤ h) :=
  k.difference_cylinder ℤ h he

/-- **Proposition II(3.13), identity.** -/
theorem proposition_II_3_13_refl (a : SkeletonGMap K (Y := Y) n) :
    (constant (a := a) (b := a) (fun _ _ ↦ rfl)).difference ℤ = 0 :=
  difference_refl ℤ a

/-- **Proposition II(3.13), concatenation.** -/
theorem proposition_II_3_13_trans (k : a.BelowHomotopy b) (l : b.BelowHomotopy c) :
    (k.trans l).difference ℤ = k.difference ℤ + l.difference ℤ :=
  k.difference_trans ℤ l

/-- **Proposition II(3.13), reversal.** -/
theorem proposition_II_3_13_symm (k : a.BelowHomotopy b) :
    k.symm.difference ℤ = -k.difference ℤ :=
  k.difference_symm ℤ

/-- **Lemma II(3.14).** For any equivariant homotopy on the lower skeleton the
coboundary of the difference is the difference of the obstruction cochains. -/
theorem lemma_II_3_14 (k : a.BelowHomotopy b) :
    (K.cellularChains ℤ).d (n + 1) n ≫ k.difference ℤ =
      K.obstructionCochain ℤ a - K.obstructionCochain ℤ b :=
  k.coboundary_difference ℤ

end Difference

section Primary

variable [Nonempty Y]
  (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
  (hY : ∀ i < n, ∀ y : Y, Subsingleton (HomotopyGroup (Fin i) Y y))

include hfree hY

omit [DiscreteTopology G] [T2Space X] in
/-- **Proposition II(3.15), extension.** Every equivariant base map extends over `Xₙ`. -/
theorem proposition_II_3_15_extension (f : C(D, Y))
    (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x) :
    ∃ a : SkeletonGMap K (Y := Y) n, a.baseMap = f :=
  K.exists_skeletal_extension hfree hY f hf

omit [DiscreteTopology G] [T2Space X] in
/-- **Proposition II(3.15), uniqueness up to homotopy on `Xₙ₋₁` relative to the base.** -/
theorem proposition_II_3_15_rel (a b : SkeletonGMap K (Y := Y) n) (e : a.baseMap = b.baseMap) :
    ∃ k : a.BelowHomotopy b, ∀ (t : I) (x : D),
      k.homotopy (t, ⟨x.1, K.base_subset_skeletonLT n x.2⟩) = a.baseMap x :=
  K.exists_belowHomotopy_rel hfree hY a b e

omit [DiscreteTopology G] [T2Space X] in
/-- **Proposition II(3.15), extension of homotopies.** The prescribed base homotopy
is retained at every parameter value. -/
theorem proposition_II_3_15_homotopy (a b : SkeletonGMap K (Y := Y) n)
    (H : a.baseMap.Homotopy b.baseMap) (hG : ∀ (γ : G) (t : I) (x : D),
      H (t, ⟨γ • x.1, K.smul_mem_base γ x.2⟩) = γ • H (t, x)) :
    ∃ k : a.BelowHomotopy b, ∀ (t : I) (x : D),
      k.homotopy (t, ⟨x.1, K.base_subset_skeletonLT n x.2⟩) = H (t, x) :=
  K.exists_belowHomotopy hfree hY a b H hG

/-- **Primary obstruction, p. 119.** Its value is invariant under equivariant
homotopy of the map on the base. -/
theorem primary_II_3_homotopy (f g : C(D, Y))
    (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x)
    (hg : ∀ (γ : G) (x : D), g ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • g x)
    (H : f.Homotopy g) (hG : ∀ (γ : G) (t : I) (x : D),
      H (t, ⟨γ • x.1, K.smul_mem_base γ x.2⟩) = γ • H (t, x)) :
    K.primaryObstruction hfree hY ℤ f hf = K.primaryObstruction hfree hY ℤ g hg :=
  K.primaryObstruction_eq_of_homotopy hfree hY ℤ f g hf hg H hG

/-- **Primary obstruction, p. 119.** Extension over `Xₙ₊₁` implies vanishing. -/
theorem primary_II_3_extension (f : C(D, Y))
    (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x)
    (b : SkeletonGMap K (Y := Y) (n + 1)) (hb : b.baseMap = f) :
    K.primaryObstruction hfree hY ℤ f hf = 0 :=
  K.primaryObstruction_zero_of_extension hfree hY ℤ f hf b hb

end Primary

end TomDieck
