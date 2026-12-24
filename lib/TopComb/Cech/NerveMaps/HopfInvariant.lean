module

public import TopComb.Cech.NerveMaps.SimplexBoundary
public import TopComb.Cohomology.BorelInduction
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic

@[expose] public section

/-!
# A cochain form of the Hopf invariant

Let `Y` be a space, `φ` a singular `ℤ/2`-cocycle of degree `q` on `Y`, `r = 2q`, and `ψ` a cochain
of degree `r - 1` with `δψ = φ ∪ φ`. For a map `g : ∂Δʳ → Y` let
`hopf φ ψ g = φ(g|front) φ(g|back) - ∑ⱼ (-1)ʲ ψ(g|jth facet)`.

* `NerveMaps.hopf_eq_of_homotopic`: it is invariant under homotopy;
* `NerveMaps.hopf_eq_zero_of_cone`: it vanishes for `b : ∂Δʳ → S` if `S` embeds in a space `C` in
  which `b` is null-homotopic, such that the classes of degree `q` of `S` extend to `C` and the
  classes of degree `q` of `C` have square zero;
* `NerveMaps.rimSum_ne_zero`: a cocycle on `∂Δ^{q+1}` with a nonzero class has a nonzero value on
  the boundary cycle.
-/

noncomputable section

open CategoryTheory Convexity Finset unitInterval
open TopComb.AlexanderSpanier TopComb.TopObstruction

namespace TopComb.NerveMaps

section RimProducts

variable {R : Type*} [CommRing R] {k l r : ℕ}

/-- The values of a cochain on the faces of the simplex with at most `r` vertices. -/
def rimTuples (h : l ≤ r) (c : C(ObSimplex l, Rim r) → R) (a : Fin l → Fin (r + 1)) : R :=
  c (layerFace h a)

theorem coboundary_rimTuples (h : l + 1 ≤ r) (c : C(ObSimplex l, Rim r) → R) :
    coboundary (rimTuples ((Nat.le_succ l).trans h) c) = rimTuples h (scob c) :=
  funext fun a => sum_congr rfl fun j _ => congrArg _ (congrArg c
    (layerFace_comp h _ a j.succAbove).symm)

/-- **The value of a product on the boundary**: `∑ⱼ ±(λ ∪ φ)(jth facet) = δλ(front) φ(back)` for a
cocycle `φ`. -/
theorem rimSum_scup {p q s : ℕ} (h : p + q = s) (c : C(ObSimplex (p + 1), Rim (s + 1)) → R)
    (d : C(ObSimplex (q + 1), Rim (s + 1)) → R) (hd : scob d = 0) (hp : p + 2 ≤ s + 1)
    (hq : q + 2 ≤ s + 1) :
    rimSum (scup h c d) = cupFun (p := p + 1) (q := q) (n := s + 1) (by omega)
      (rimTuples hp (scob c)) (rimTuples ((Nat.le_succ _).trans hq) d) id := by
  have h1 := congrFun (funext (coboundary_cupFun h (rimTuples ((Nat.le_succ _).trans hp) c)
    (rimTuples ((Nat.le_succ _).trans hq) d))) id
  rw [coboundary_rimTuples hp, coboundary_rimTuples hq, hd] at h1
  have h2 : cupFun (n := s + 1) (p := p) (q := q + 1) (by omega)
      (rimTuples ((Nat.le_succ _).trans hp) c)
      (rimTuples hq (0 : C(ObSimplex (q + 2), Rim (s + 1)) → R)) id = 0 := mul_zero _
  rw [h2, mul_zero, add_zero] at h1
  refine Eq.trans (sum_congr rfl fun j _ => congrArg _ ?_) h1
  refine congrArg₂ (· * ·) (congrArg c ?_) (congrArg d ?_)
  · exact layerFace_comp le_rfl _ j.succAbove (front h)
  · exact layerFace_comp le_rfl _ j.succAbove (back h)

theorem rimSum_sub (c d : C(ObSimplex k, Rim k) → R) : rimSum (c - d) = rimSum c - rimSum d := by
  simp only [rimSum, Pi.sub_apply, smul_sub, sum_sub_distrib]

end RimProducts

section Homotopy

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homotopic maps induce equal maps in singular cohomology. -/
theorem cohomologyMap_eq_of_homotopic {K : Type} [CommRing K] {f g : C(X, Y)} (h : f.Homotopic g)
    (n : ℕ) : cohomologyMap (K := K) (TopCat.ofHom f) n = cohomologyMap (TopCat.ofHom g) n := by
  obtain ⟨H⟩ := h
  exact congrArg ModuleCat.Hom.hom
    (TopCat.Homotopy.congr_singularCohomologyMap (f := TopCat.ofHom f) (g := TopCat.ofHom g) H
      (ModuleCat.of K K) K (ModuleCat.of K K) n)

theorem cohomologyMap_comp_apply {K : Type} [CommRing K] {Z : Type} [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) (x : CohomologyGroup K (TopCat.of Z) n) :
    cohomologyMap (TopCat.ofHom (g.comp f)) n x =
      cohomologyMap (TopCat.ofHom f) n (cohomologyMap (TopCat.ofHom g) n x) := by
  rw [cohomologyMap, TopCat.ofHom_comp, TopCat.singularCohomologyMap_comp]
  rfl

theorem cohomologyMap_id_apply {K : Type} [CommRing K] (n : ℕ)
    (x : CohomologyGroup K (TopCat.of X) n) :
    cohomologyMap (TopCat.ofHom (.id X)) n x = x := by
  rw [cohomologyMap, TopCat.ofHom_id, TopCat.singularCohomologyMap_id]
  rfl

/-- The inclusion of `X` in the cylinder at time `t`. -/
def cylIncl (X : Type) [TopologicalSpace X] (t : I) : C(X, I × X) := ⟨fun x => (t, x), by fun_prop⟩

theorem cylIncl_homotopic : (cylIncl X 0).Homotopic (cylIncl X 1) :=
  ⟨⟨.id _, fun _ => rfl, fun _ => rfl⟩⟩

theorem subsingleton_cylinder {K : Type} [CommRing K] {n : ℕ}
    [Subsingleton (CohomologyGroup K (TopCat.of X) n)] :
    Subsingleton (CohomologyGroup K (TopCat.of (I × X)) n) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have h : ((cylIncl X 0).comp ⟨Prod.snd, continuous_snd⟩ : C(I × X, I × X)).Homotopic (.id _) :=
    ⟨⟨⟨fun z => (z.1 * z.2.1, z.2.2), by fun_prop⟩, fun x => by simp [cylIncl],
      fun x => by simp⟩⟩
  rw [← cohomologyMap_id_apply n x, ← cohomologyMap_eq_of_homotopic h, cohomologyMap_comp_apply,
    Subsingleton.elim (cohomologyMap (TopCat.ofHom (cylIncl X 0)) n x) 0, map_zero]

end Homotopy

section Hopf

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {q r : ℕ}

/-- **The Hopf invariant of a map `∂Δʳ → Y`**, `r = 2q`, for cochains `φ`, `ψ` with
`δψ = φ ∪ φ`. -/
def hopf (hr : q + q = r) (hq : q + 1 ≤ r) (φ : C(ObSimplex (q + 1), Y) → ZMod 2)
    (ψ : C(ObSimplex r, Y) → ZMod 2) (g : C(Rim r, Y)) : ZMod 2 :=
  φ (g.comp (layerFace hq (front hr))) * φ (g.comp (layerFace hq (back hr))) -
    rimSum (spull g ψ)

theorem hopf_comp (hr : q + q = r) (hq : q + 1 ≤ r) (φ : C(ObSimplex (q + 1), Y) → ZMod 2)
    (ψ : C(ObSimplex r, Y) → ZMod 2) (j : C(X, Y)) (g : C(Rim r, X)) :
    hopf hr hq φ ψ (j.comp g) = hopf hr hq (spull j φ) (spull j ψ) g := rfl

/-- **Homotopy invariance of the Hopf invariant.** -/
theorem hopf_eq_of_homotopic (hr : q + q = r) (hq : 2 ≤ q)
    [hX : Subsingleton (CohomologyGroup (ZMod 2) (TopCat.of (Rim r)) q)]
    {φ : C(ObSimplex (q + 1), Y) → ZMod 2} {ψ : C(ObSimplex r, Y) → ZMod 2} (hφ : scob φ = 0)
    (hψ : scob ψ = scup hr φ φ) {g₀ g₁ : C(Rim r, Y)} (h : g₀.Homotopic g₁) :
    hopf hr (by omega) φ ψ g₀ = hopf hr (by omega) φ ψ g₁ := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  obtain ⟨H⟩ := h
  have hT := subsingleton_cylinder (K := ZMod 2) (X := Rim (k + 2)) (n := p + 1)
  let G : C(I × Rim (k + 2), Y) := H.toContinuousMap
  have hG₀ : G.comp (cylIncl _ 0) = g₀ := ContinuousMap.ext fun x => H.apply_zero x
  have hG₁ : G.comp (cylIncl _ 1) = g₁ := ContinuousMap.ext fun x => H.apply_one x
  have hGφ : scob (spull G φ) = 0 := by
    rw [scob_spull, hφ]
    rfl
  -- a primitive of the pullback on the cylinder
  obtain ⟨x, hx⟩ := exists_class_of_scob hGφ
  obtain ⟨c, hc⟩ := hx.eq_zero_iff.1 (Subsingleton.elim x 0)
  let κ := scup (n := k + 1) (by omega : p + (p + 1) = k + 1) c (spull G φ) - spull G ψ
  have hκ : scob κ = 0 := by
    rw [scob_sub, scob_scup_of_right _ _ _ hGφ, hc, scob_spull, hψ, ← scup_spull, sub_self]
  obtain ⟨y, hy⟩ := exists_class_of_scob hκ
  -- the value on the boundary at the time `t`
  have key (t : I) : rimSum (spull (cylIncl _ t) κ) =
      hopf hr (by omega) φ ψ (G.comp (cylIncl _ t)) := by
    have h1 : spull (cylIncl _ t) κ = scup (n := k + 1) (by omega : p + (p + 1) = k + 1)
        (spull (cylIncl _ t) c) (spull (cylIncl _ t) (spull G φ)) -
          spull (G.comp (cylIncl _ t)) ψ := rfl
    have h2 : scob (spull (cylIncl (Rim (k + 2)) t) (spull G φ)) = 0 := by
      rw [scob_spull, hGφ]
      rfl
    rw [h1, rimSum_sub, rimSum_scup _ _ _ h2 (by omega) (by omega), scob_spull, hc]
    rfl
  obtain ⟨b, hb⟩ := ((hy.map (cylIncl _ 0)).eq_iff (hy.map (cylIncl _ 1))).1
    (LinearMap.congr_fun (cohomologyMap_eq_of_homotopic cylIncl_homotopic _) y)
  have h3 := rimSum_scob b
  rw [hb, rimSum_sub, key, key, hG₀, hG₁] at h3
  exact sub_eq_zero.1 h3

/-- **The Hopf invariant of a composition.** Let `b : ∂Δʳ → S` be null-homotopic in a space
`C ⊇ S` such that the classes of degree `q` of `S` extend to `C` and have square zero in `C`. Then
the Hopf invariant of `b` is zero. -/
theorem hopf_eq_zero_of_cone {S C : Type} [TopologicalSpace S] [TopologicalSpace C] (hr : q + q = r)
    (hq : 1 ≤ q) [hS : Subsingleton (CohomologyGroup (ZMod 2) (TopCat.of S) (r - 1))]
    (b : C(Rim r, S)) (i : C(S, C)) (hi : Function.Injective i) (hb : (i.comp b).Nullhomotopic)
    (hsurj : Function.Surjective (cohomologyMap (K := ZMod 2) (TopCat.ofHom i) q))
    (hsq : ∀ x : CohomologyGroup (ZMod 2) (TopCat.of C) q, cohomologyCup hr x x = 0)
    {φ : C(ObSimplex (q + 1), S) → ZMod 2} {ψ : C(ObSimplex r, S) → ZMod 2} (hφ : scob φ = 0)
    (hψ : scob ψ = scup hr φ φ) : hopf hr (by omega) φ ψ b = 0 := by
  classical
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  -- an extension of `φ` to `C`
  obtain ⟨x, hx⟩ := exists_class_of_scob hφ
  obtain ⟨z, hz⟩ := hsurj x
  obtain ⟨c, hc⟩ := exists_sRepresents z
  obtain ⟨m, hm⟩ := ((hc.map i).eq_iff hx).1 hz
  let m' (τ : C(ObSimplex (p + 1), C)) : ZMod 2 :=
    if h : ∃ τ', τ = i.comp τ' then m h.choose else 0
  have hm' : spull i m' = m := funext fun τ => by
    have h : ∃ τ', i.comp τ = i.comp τ' := ⟨τ, rfl⟩
    have h1 : h.choose = τ := ContinuousMap.ext fun p =>
      hi (DFunLike.congr_fun h.choose_spec p).symm
    refine (dite_eq_left h).trans ?_
    rw [h1]
  let d := c - scob m'
  have hd : scob d = 0 := by rw [scob_sub, hc.scob_eq_zero, scob_scob, sub_zero]
  have hdi : spull i d = φ := by
    have h1 : spull i d = spull i c - scob (spull i m') := rfl
    rw [h1, hm', hm, sub_sub_cancel]
  -- a primitive of the square
  obtain ⟨w, hw⟩ := exists_class_of_scob hd
  obtain ⟨e, he⟩ := (hw.cup hr hw).eq_zero_iff.1 (hsq w)
  have hei : scob (spull i e - ψ) = 0 := by
    rw [scob_sub, scob_spull, he, ← scup_spull, hdi, hψ, sub_self]
  obtain ⟨y, hy⟩ := exists_class_of_scob hei
  obtain ⟨t, ht⟩ := hy.eq_zero_iff.1 (hS.elim y 0)
  -- the simplex in `C` with boundary `b`
  obtain ⟨v, hv⟩ := extend_rim hb
  have hface {l : ℕ} (h : l ≤ k + 2) (a : Fin l → Fin (k + 3)) :
      v.comp (simplexMap a) = i.comp (b.comp (layerFace h a)) :=
    ContinuousMap.ext fun p => hv (layerFace h a p)
  have h1 : scob e v = rimSum (spull b (spull i e)) := sum_congr rfl fun j _ =>
    congrArg _ (congrArg e (hface le_rfl j.succAbove))
  have h2 : scup hr d d v = φ (b.comp (layerFace (by omega) (front hr))) *
      φ (b.comp (layerFace (by omega) (back hr))) := by
    refine congrArg₂ (· * ·) ?_ ?_
    · exact (congrArg d (hface (by omega) (front hr))).trans (congrFun hdi _)
    · exact (congrArg d (hface (by omega) (back hr))).trans (congrFun hdi _)
  have h3 : rimSum (spull b (spull i e)) - rimSum (spull b ψ) = 0 := by
    rw [← rimSum_sub, ← rimSum_scob (spull b t)]
    exact congrArg rimSum (congrArg (spull b) ht.symm)
  rw [hopf, ← h2, ← he, h1, h3]

end Hopf

section Spheres

open Metric

theorem nonempty_rim_homeomorph (n : ℕ) :
    Nonempty (Rim (n + 3) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) :=
  let ⟨e⟩ := nonempty_obBoundary_homeomorph_sphere n
  ⟨(layerHomeomorph (n + 2) (n + 4)).symm.trans e⟩

/-- The model of the sphere in the category of spaces. -/
def sphereHomeo (n : ℕ) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ TopCat.sphere.{0} n :=
  Homeomorph.ulift.symm

theorem subsingleton_sphere {n i : ℕ} (h : i + 1 ≠ n) : Subsingleton
    (CohomologyGroup (ZMod 2) (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
      (i + 1)) := by
  have h1 : Subsingleton (CohomologyGroup (ZMod 2) (TopCat.sphere.{0} n) (i + 1)) :=
    ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularCohomology_topCatSphere_of_ne (ZMod 2) (ModuleCat.of _ _) n i h)
  exact (bijective_singularCohomologyMap_homeomorph (ZMod 2) (sphereHomeo n)
    (i + 1)).2.subsingleton

theorem subsingleton_rim {n i : ℕ} (h : i ≠ n + 1) :
    Subsingleton (CohomologyGroup (ZMod 2) (TopCat.of (Rim (n + 3))) (i + 1)) := by
  obtain ⟨e⟩ := nonempty_rim_homeomorph n
  have := subsingleton_sphere (n := n + 2) (i := i) (by omega)
  exact (bijective_singularCohomologyMap_homeomorph (ZMod 2) e (i + 1)).2.subsingleton

/-- There is at most one nonzero class of degree `n + 2` on `∂Δ^{n+3}`. -/
theorem rim_class_eq {n : ℕ} {x y : CohomologyGroup (ZMod 2) (TopCat.of (Rim (n + 3))) (n + 2)}
    (hx : x ≠ 0) (hy : y ≠ 0) : x = y := by
  obtain ⟨e⟩ := nonempty_rim_homeomorph n
  let e' : TopCat.sphere.{0} (n + 2) ≃ₜ Rim (n + 3) := (e.trans (sphereHomeo (n + 2))).symm
  let f := cohomologyMap (K := ZMod 2) (TopCat.ofHom ⟨e', e'.continuous⟩) (n + 2)
  have hf : Function.Injective f :=
    (bijective_singularCohomologyMap_homeomorph (ZMod 2) e' (n + 2)).1
  let s := TauCeti.singularCohomologyTopCatSphereEquiv (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
    (n + 1)
  have h2 (z : CohomologyGroup (ZMod 2) (TopCat.of (Rim (n + 3))) (n + 2)) (hz : z ≠ 0) :
      s (f z) = (1 : ZMod 2) := by
    have h3 : s (f z) ≠ (0 : ZMod 2) := fun h => hz (hf (s.injective (by
      rw [map_zero, map_zero]; exact h)))
    revert h3
    generalize (s (f z) : ZMod 2) = t
    revert t
    decide
  exact hf (s.injective ((h2 x hx).trans (h2 y hy).symm))

/-- **The value on the boundary cycle.** A cocycle of degree `n + 2` on `∂Δ^{n+3}` with a nonzero
class has a nonzero value on the boundary cycle. -/
theorem rimSum_ne_zero {n : ℕ} {c : C(ObSimplex (n + 3), Rim (n + 3)) → ZMod 2}
    {x : CohomologyGroup (ZMod 2) (TopCat.of (Rim (n + 3))) (n + 2)} (hc : SRepresents c x)
    (hx : x ≠ 0) : rimSum c ≠ 0 := by
  obtain ⟨κ, hκ, h1⟩ := exists_rimSum_ne_zero (n + 2)
  obtain ⟨y, hy⟩ := exists_class_of_scob hκ
  have hy0 : y ≠ 0 := fun h => h1 (by
    obtain ⟨b, hb⟩ := hy.eq_zero_iff.1 h
    rw [← hb, rimSum_scob])
  obtain ⟨b, hb⟩ := (hc.eq_iff hy).1 (rim_class_eq hx hy0)
  have h2 := rimSum_scob b
  rw [hb, rimSum_sub, sub_eq_zero] at h2
  rwa [h2]

end Spheres

end TopComb.NerveMaps
