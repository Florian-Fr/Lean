module

public import TopComb.WreathSquare.ElementaryAbelianDetection
public import TopComb.WreathSquare.Tower

@[expose] public section

/-!
# The cohomology of the iterated wreath products in low degrees

* `Height.bijective_pull_prodMap`: if two maps `f`, `g` of spaces induce isomorphisms in mod-2
  cohomology in degrees `≤ n`, then so does `f × g`, for spaces of finite type.
* `WreathTower.toInfinite k m`: the map `WreathTower k m → InfiniteWreathTower m` induced by the
  inclusion `S^k ⊆ S^∞`, that is, the map `Pe(ℝ^{k+1}, 2^m)/𝒮_m → Pe(ℝ^∞, 2^m)/𝒮_m`.
* `WreathTower.bijective_pull_toInfinite`: **it induces isomorphisms in mod-2 cohomology in degrees
  less than `k`.**
* `WreathTower.wreathCohomologyEquiv`: so the cohomology `Hⁿ(𝒮_m; 𝔽₂)` of the iterated wreath
  product is `Hⁿ(Pe(ℝ^{k+1}, 2^m)/𝒮_m; 𝔽₂)`, for `n < k`.

This is the comparison between the cases `d = k + 1 < ∞` and `d = ∞` in Section 3 of
P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant cohomology of
configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

noncomputable section

open Module TauCeti
open TopComb.Postnikov (pull pull_comp pull_id)

namespace TopComb

open Height

/-! ### Products of maps -/

namespace Height

variable {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y'] {n : ℕ}

/-- The Künneth formula: the external products `a × b` of homogeneous classes span
`Hⁿ(X × Y; 𝔽₂)`. -/
theorem span_cross (hY : ∀ p, Module.Finite F (H Y p)) (n : ℕ) :
    Submodule.span F {z : H (X × Y) n | ∃ p q, ∃ (h : p + q = n) (a : H X p) (b : H Y q),
      cross h a b = z} = ⊤ := by
  let b := homogeneousBasis (X := X) fun p ↦ Basis.ofVectorSpace F (H X p)
  let c := homogeneousBasis (X := Y) fun p ↦ Basis.ofVectorSpace F (H Y p)
  have h (q) : crossBasis hY b c q = cls (q.1.1 + q.2.1) (cross rfl
      (Basis.ofVectorSpace F (H X q.1.1) q.1.2) (Basis.ofVectorSpace F (H Y q.2.1) q.2.2)) := by
    obtain ⟨i, j⟩ := q
    rw [crossBasis_apply, homogeneousBasis_apply, homogeneousBasis_apply, crossRing_cls rfl]
  refine eq_top_iff.mpr ((degreeBasis _ (fun q ↦ ⟨_, h q⟩) n).span_eq.symm.le.trans
    (Submodule.span_mono ?_))
  rintro _ ⟨⟨q, rfl⟩, rfl⟩
  exact ⟨_, _, rfl, _, _, by rw [degreeBasis_apply, h, cls_apply_same]⟩

/-- The product of two maps that are surjective in cohomology in degrees `≤ n` is surjective in
degree `n`. -/
theorem surjective_pull_prodMap (hY : ∀ p, Module.Finite F (H Y p)) (f : C(X, X')) (g : C(Y, Y'))
    (hf : ∀ p ≤ n, Function.Surjective (pull f R p))
    (hg : ∀ p ≤ n, Function.Surjective (pull g R p)) :
    Function.Surjective (pull (f.prodMap g) R n) := by
  have h : LinearMap.range (pull (f.prodMap g) R n).hom = ⊤ → Function.Surjective
      (pull (f.prodMap g) R n) := LinearMap.range_eq_top.mp
  refine h (eq_top_iff.mpr ?_)
  rw [← span_cross hY, Submodule.span_le]
  rintro _ ⟨p, q, h, a, b, rfl⟩
  obtain ⟨a, rfl⟩ := hf p (by omega) a
  obtain ⟨b, rfl⟩ := hg q (by omega) b
  exact ⟨cross h a b, pull_prodMap_cross f g h a b⟩

/-- The coefficients of the class `x × y`. -/
theorem crossCoefficient_crossRing_eq_smul (hY : ∀ p, Module.Finite F (H Y p)) {J : Type*}
    [DecidableEq J] (c : Basis J F (HRing Y)) (j : J) (x : HRing X) (y : HRing Y) :
    crossCoefficient hY c j (crossRing x y) = c.repr y j • x := by
  let l : HRing Y →ₗ[F] HRing (X × Y) :=
    (LinearMap.mulLeft F (pullRing (.fst : C(X × Y, X)) x)).comp
      (pullLinear (.snd : C(X × Y, Y)))
  have h : (crossCoefficient hY c j).comp l =
      (((Finsupp.lapply j).comp c.repr.toLinearMap).smulRight x : HRing Y →ₗ[F] HRing X) := by
    refine c.ext fun j' ↦ ?_
    change crossCoefficient hY c j (crossRing x (c j')) = c.repr (c j') j • x
    rw [crossCoefficient_crossRing, Basis.repr_self, Finsupp.single_apply, ite_smul, one_smul,
      zero_smul]
  exact LinearMap.congr_fun h y

/-- If `f` is injective in cohomology in degrees `≤ n`, then so is `f × id` in degree `n`. -/
theorem injective_pull_prodMap_id (hY : ∀ p, Module.Finite F (H Y p)) (f : C(X, X'))
    (hf : ∀ p ≤ n, Function.Injective (pull f R p)) :
    Function.Injective (pull (f.prodMap (.id Y)) R n) := by
  classical
  let c := Basis.ofVectorSpace F (HRing Y)
  -- the coefficients of a class of degree `n` have degree at most `n`
  have hdeg (j) (m : ℕ) (hm : n < m) (z : H (X' × Y) n) :
      crossCoefficient hY c j (cls n z) m = 0 := by
    have hz : z ∈ Submodule.span F _ := (span_cross (X := X') hY n).symm ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | zero => rw [map_zero, map_zero, DirectSum.zero_apply]
    | add x y _ _ hx hy => rw [map_add, map_add, DirectSum.add_apply, hx, hy, add_zero]
    | smul r x _ hx => rw [map_smul, map_smul, DirectSum.smul_apply, hx, smul_zero]
    | mem x hx =>
      obtain ⟨p, q, h, a, b, rfl⟩ := hx
      rw [← crossRing_cls h, crossCoefficient_crossRing_eq_smul, DirectSum.smul_apply,
        cls_apply_ne (by omega), smul_zero]
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  refine cls_injective n ((eq_zero_of_crossCoefficient hY c fun j ↦ ?_).trans (map_zero _).symm)
  refine DFunLike.ext _ _ fun m ↦ ?_
  rcases lt_or_ge n m with hm | hm
  · exact hdeg j m hm z
  · refine hf m hm ?_
    rw [← pullRing_apply, ← crossCoefficient_pullRing, pullRing_cls, hz, map_zero, map_zero]
    exact (map_zero _).symm

/-- **Products of maps.** If `f` and `g` induce isomorphisms in mod-2 cohomology in degrees `≤ n`,
then so does `f × g` in degree `n`, for spaces with finite dimensional cohomology groups. -/
theorem bijective_pull_prodMap (hX : ∀ p, Module.Finite F (H X p))
    (hY : ∀ p, Module.Finite F (H Y p)) (hY' : ∀ p, Module.Finite F (H Y' p)) (f : C(X, X'))
    (g : C(Y, Y')) (hf : ∀ p ≤ n, Function.Bijective (pull f R p))
    (hg : ∀ p ≤ n, Function.Bijective (pull g R p)) :
    Function.Bijective (pull (f.prodMap g) R n) := by
  refine ⟨?_, surjective_pull_prodMap hY f g (fun p hp ↦ (hf p hp).2) fun p hp ↦ (hg p hp).2⟩
  have h1 : f.prodMap g = (f.prodMap (.id Y')).comp ((ContinuousMap.prodSwap.comp
      (g.prodMap (.id X))).comp ContinuousMap.prodSwap) := ContinuousMap.ext fun _ ↦ rfl
  have hs {A B : Type} [TopologicalSpace A] [TopologicalSpace B] :
      Function.Injective (pull (.prodSwap : C(A × B, B × A)) R n) :=
    Function.LeftInverse.injective (g := pull (.prodSwap : C(B × A, A × B)) R n) fun x ↦ by
      rw [← pull_comp]
      exact pull_id x
  intro x y hxy
  rw [h1, pull_comp, pull_comp, pull_comp, pull_comp, pull_comp, pull_comp] at hxy
  exact injective_pull_prodMap_id hY' f (fun p hp ↦ (hf p hp).1)
    (hs (injective_pull_prodMap_id hX g (fun p hp ↦ (hg p hp).1) (hs hxy)))

end Height

/-! ### Wreath squares -/

namespace InfiniteWreathSquare

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k n : ℕ}

/-- **Comparison of the wreath squares.** If `f : X → Y` induces isomorphisms in mod-2 cohomology in
degrees `< k`, then so does the map `(X × X × S^k)/± → (Y × Y × S^∞)/±`. -/
theorem bijective_pull_ofFinite_comp_map (hX : ∀ p, Module.Finite F (H X p))
    (hY : ∀ p, Module.Finite F (H Y p)) (f : C(X, Y))
    (hf : ∀ p < k, Function.Bijective (pull f R p)) (hn : n < k) :
    Function.Bijective (pull ((ofFinite Y k).comp (WreathSquare.map f)) R n) := by
  let g : C(WreathSquare.Cover X k, Cover Y) :=
    (Cover.ofFinite Y k).comp (WreathSquare.Cover.map f (.id _))
  refine DoubleCover.bijective_pull_base (N := n) WreathSquare.isQuotientCoveringMap_mk
    isQuotientCoveringMap_mk g _ (fun p ↦ ?_) (fun p ↦ ?_) (fun m hm ↦ ?_) n le_rfl
  · exact ((congrArg (ofFinite Y k) (WreathSquare.map_mk f p.1 p.2.1 p.2.2)).trans
      (ofFinite_mk _ _ p.2.2)).symm
  · exact congrArg (fun t ↦ ((f p.2.1, f p.1, t) : Y × Y × InfiniteSphere))
      (InfiniteSphere.ofSphere_neg p.2.2)
  · obtain ⟨s⟩ := TopComb.sphere_nonempty k
    have h1 : Function.Bijective (pull (WreathSquare.Cover.slice X s) R m) := by
      refine Function.bijective_iff_has_inverse.mpr ⟨pull WreathSquare.Cover.toProd R m,
        WreathSquare.Cover.pull_toProd_pull_slice hX (by omega) s, fun x ↦ ?_⟩
      rw [← pull_comp]
      exact pull_id x
    have h2 := Cover.bijective_pull_slice (X := Y) (InfiniteSphere.ofSphere k s) m
    have h3 := bijective_pull_prodMap (n := m) hX hX hY f f (fun p hp ↦ hf p (by omega))
      fun p hp ↦ hf p (by omega)
    have h4 : ⇑(pull (WreathSquare.Cover.slice X s) R m) ∘ ⇑(pull g R m) =
        ⇑(pull (f.prodMap f) R m) ∘
          ⇑(pull (Cover.slice Y (InfiniteSphere.ofSphere k s)) R m) := funext fun x ↦
      (pull_comp (WreathSquare.Cover.slice X s) g R m x).symm.trans
        (pull_comp (f.prodMap f) (Cover.slice Y (InfiniteSphere.ofSphere k s)) R m x)
    exact h1.of_comp_iff' _ |>.mp (h4 ▸ h3.comp h2)

end InfiniteWreathSquare

/-! ### The towers -/

namespace WreathTower

open GroupCohomologyTwo

/-- The cohomology groups of `Pe(ℝ^∞, 2^m)/𝒮_m` are finite dimensional. -/
theorem finite_cohomology_infinite (m p : ℕ) : Module.Finite F (H (InfiniteWreathTower m) p) :=
  have := finite_cohomology_classifyingSpace (G := IteratedWreath m) p
  Module.Finite.equiv (freeModelEquiv (isQuotientCoveringMap_infiniteOrbitProj m) p)

/-- **The map `Pe(ℝ^{k+1}, 2^m)/𝒮_m → Pe(ℝ^∞, 2^m)/𝒮_m`** induced by the inclusion `S^k ⊆ S^∞`. -/
def toInfinite (k : ℕ) : ∀ m, C(WreathTower k m, InfiniteWreathTower m)
  | 0 => .const _ PUnit.unit
  | m + 1 => (InfiniteWreathSquare.ofFinite (InfiniteWreathTower m) k).comp
      (WreathSquare.map (toInfinite k m))

/-- **The cohomology in low degrees.** The restriction
`Hⁿ(Pe(ℝ^∞, 2^m)/𝒮_m; 𝔽₂) → Hⁿ(Pe(ℝ^{k+1}, 2^m)/𝒮_m; 𝔽₂)` is bijective for `n < k`. -/
theorem bijective_pull_toInfinite (k m : ℕ) :
    ∀ n < k, Function.Bijective (pull (toInfinite k m) R n) := by
  induction m with
  | zero =>
    intro n _
    refine Function.bijective_iff_has_inverse.mpr
      ⟨pull (.const (InfiniteWreathTower 0) default : C(_, WreathTower k 0)) R n, fun x ↦ ?_,
        fun x ↦ ?_⟩ <;>
    · rw [← pull_comp]
      exact pull_id x
  | succ m ih =>
    exact fun n hn ↦ InfiniteWreathSquare.bijective_pull_ofFinite_comp_map
      (finite_cohomology k m) (finite_cohomology_infinite m) (toInfinite k m) ih hn

/-- **The cohomology of the iterated wreath product** `𝒮_m` in degrees `n < k` is the cohomology of
the space `WreathTower k m = Pe(ℝ^{k+1}, 2^m)/𝒮_m`. -/
def wreathCohomologyEquiv {k n : ℕ} (m : ℕ) (hn : n < k) :
    H (classifyingSpace (IteratedWreath m)) n ≃ₗ[F] H (WreathTower k m) n :=
  (freeModelEquiv (isQuotientCoveringMap_infiniteOrbitProj m) n).trans
    (LinearEquiv.ofBijective (pull (toInfinite k m) R n).hom (bijective_pull_toInfinite k m n hn))

theorem wreathCohomologyEquiv_apply {k n : ℕ} (m : ℕ) (hn : n < k)
    (x : H (classifyingSpace (IteratedWreath m)) n) : wreathCohomologyEquiv m hn x =
      pull (toInfinite k m) R n (freeModelEquiv (isQuotientCoveringMap_infiniteOrbitProj m) n x) :=
  rfl

end WreathTower

end TopComb
