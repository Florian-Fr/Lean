module

public import TopComb.Cech.NerveMaps.SingularFunctions

@[expose] public section

/-!
# Extension of maps on nerves and the Hopf invariant

Let `Y` be a simply connected space with base point `y` whose homotopy groups in the degrees
`q ≤ i ≤ 2q - 2` are finite `2`-groups, `φ` a singular `ℤ/2`-cocycle of degree `q` on `Y` and `ψ` a
cochain of degree `2q - 1` such that for every map `g : ∂Δ^{2q} → Y`
`φ(g|front) φ(g|back) = ∑ⱼ ψ(g|jth facet)`. Suppose that `φ` does not vanish on some map of the
`q`-simplex that is constant on the boundary. If `F` is a space with `Ȟⁱ(F; ℤ/2) = 0` for
`q < i < 2q`, then `x² = 0` for every `x ∈ Ȟ^q(F; ℤ/2)`
(`NerveMaps.ringCup_self_eq_zero_of_values`).

For the proof, `φ` defines a surjection `ε : π_q(Y) → ℤ/2` (`NerveMaps.exists_valueHom`). A cocycle
that represents `x` lifts along `ε` on a finer covering, and the lift is realized by a map of the
`(q + 1)`-skeleton of the nerve into `Y`. This map extends to the `(2q - 1)`-skeleton after finitely
many refinements, without a change on the `q`-simplices, since all obstructions are coboundaries on
finer coverings. Then `ψ` gives a primitive of the square of the cocycle.
-/

noncomputable section

open CategoryTheory Convexity Finset
open TopComb.AlexanderSpanier TopComb.TopObstruction TopComb.Cech

namespace TopComb.NerveMaps

universe u

section Value

variable {Y : Type} [TopologicalSpace Y] {n : ℕ} {A : Type} [AddCommGroup A]

/-- The faces of the simplex with at most `m` vertices. -/
def layerFace {k m l : ℕ} (h : k ≤ m) (e : Fin k → Fin l) : C(ObSimplex k, Layer m l) :=
  ⟨fun p => ⟨p.map e, (Layer.card_map _ _).trans ((card_le_univ _).trans
    ((Fintype.card_fin k).le.trans h))⟩, (StdSimplex.continuous_map ℝ e).subtype_mk _⟩

theorem layerFace_succAbove {k : ℕ} (j : Fin (k + 1)) :
    layerFace le_rfl j.succAbove = Layer.facet j := rfl

theorem isTuple_top {k l : ℕ} [NeZero k] {a : Fin k → Fin l} (ha : StrictMono a) :
    IsTuple (⊤ : AbstractSimplicialComplex (Fin l)) a :=
  ⟨ha, TauCeti.AbstractSimplicialComplex.mem_top_iff.2 (univ_nonempty.image _)⟩

/-- **The relation between the values on the faces.** Let `v₀, …, v_{n+3}` be maps of the simplex
with `n + 3` vertices that are constant on the boundary, and let `aⱼ` be the change of the class
from the constant map to `vⱼ`. If `∑ⱼ (-1)ʲ aⱼ = 0`, then `∑ⱼ (-1)ʲ φ(vⱼ) = 0` for every cocycle
`φ`. -/
theorem sum_values_eq_zero (c : BoundaryClass Y n A) (y : Y)
    {φ : C(ObSimplex (n + 3), Y) → ZMod 2} (hφ : scob φ = 0)
    (v : Fin (n + 4) → C(ObSimplex (n + 3), Y)) (a : Fin (n + 4) → A)
    (hv : ∀ j, ∀ p : ObSimplex (n + 3), p.weights.support.card ≤ n + 2 → v j p = y)
    (hc : ∀ j, Layer.Change c.toFun (.const _ y) (v j) (a j))
    (ha : ∑ j : Fin (n + 4), (-1 : ℤ) ^ j.val • a j = 0) :
    ∑ j : Fin (n + 4), (-1 : ℤ) ^ j.val • φ (v j) = 0 := by
  classical
  let K : AbstractSimplicialComplex (Fin (n + 4)) := ⊤
  have h0 : IsLayerMap K (n + 3) fun _ => y := .const y
  let v' (e : Fin (n + 3) → Fin (n + 4)) : C(ObSimplex (n + 3), Y) :=
    if h : ∃ j : Fin (n + 4), e = j.succAbove then v h.choose else .const _ y
  have hv' (j : Fin (n + 4)) : v' j.succAbove = v j := by
    have h : ∃ i : Fin (n + 4), j.succAbove = i.succAbove := ⟨j, rfl⟩
    rw [show v' j.succAbove = v h.choose from dite_eq_left h,
      ← Fin.succAbove_left_injective h.choose_spec]
  obtain ⟨g, hg, hgl, hgt⟩ := exists_extension (h0.mono_left (Nat.le_succ _)) v'
    fun e _ p hp => by
      by_cases h : ∃ j : Fin (n + 4), e = j.succAbove
      · rw [show v' e = v h.choose from dite_eq_left h]
        exact hv _ p hp
      · rw [show v' e = .const _ y from dite_eq_right h]
        rfl
  have hid : IsTuple K (id : Fin (n + 4) → Fin (n + 4)) := isTuple_top strictMono_id
  have hfacet (j : Fin (n + 4)) : (hg.restrict hid).comp (Layer.facet j) = v j := by
    rw [hg.restrict_comp_facet hid j (hid.succAbove j), ← hv' j]
    exact ContinuousMap.ext fun p => hgt _ (hid.succAbove j) p
  have hd := Layer.difference (c := c.toFun) c.sum_eq_zero c.fold_eq_zero (.const _ y)
    (hg.restrict hid) (fun p hp => hgl _ ?_) a fun j => by rw [hfacet]; exact hc j
  · rw [ha, c.const_eq_zero, sub_zero] at hd
    obtain ⟨w, hw⟩ := extend_rim ((c.eq_zero_iff _).1 hd)
    refine Eq.trans (sum_congr rfl fun j _ => ?_) (congrFun hφ w)
    refine congrArg _ (congrArg φ ?_)
    rw [← hfacet j]
    exact ContinuousMap.ext fun p => (hw (Layer.facet j p)).symm
  · rw [StdSimplex.map_id]
    exact Nat.le_of_lt_succ hp

/-- **The homomorphism of a cocycle.** A cocycle `φ` that vanishes on the constant simplex defines a
homomorphism `ε : A → ℤ/2` with `φ(v) = ε(a)` for every map `v` of the simplex that is constant on
the boundary and differs from the constant map by `a`. -/
theorem exists_valueHom [PathConnectedSpace Y] (c : BoundaryClass Y n A) (y : Y)
    {φ : C(ObSimplex (n + 3), Y) → ZMod 2} (hφ : scob φ = 0) (hy : φ (.const _ y) = 0) :
    ∃ ε : A →+ ZMod 2, ∀ (v : C(ObSimplex (n + 3), Y)) (a : A),
      (∀ p : ObSimplex (n + 3), p.weights.support.card ≤ n + 2 → v p = y) →
      Layer.Change c.toFun (.const _ y) v a → φ v = ε a := by
  have hconst : Layer.Change c.toFun (.const _ y) (.const _ y) 0 :=
    ⟨.const _ y, c.const_eq_zero y, fun _ => rfl, fun _ _ => rfl⟩
  -- three faces
  have key {v₀ v₁ v₂ : C(ObSimplex (n + 3), Y)} {a b : A}
      (h₀ : ∀ p : ObSimplex (n + 3), p.weights.support.card ≤ n + 2 → v₀ p = y)
      (h₁ : ∀ p : ObSimplex (n + 3), p.weights.support.card ≤ n + 2 → v₁ p = y)
      (h₂ : ∀ p : ObSimplex (n + 3), p.weights.support.card ≤ n + 2 → v₂ p = y)
      (c₀ : Layer.Change c.toFun (.const _ y) v₀ a)
      (c₁ : Layer.Change c.toFun (.const _ y) v₁ (a + b))
      (c₂ : Layer.Change c.toFun (.const _ y) v₂ b) : φ v₁ = φ v₀ + φ v₂ := by
    have h := sum_values_eq_zero c y hφ
      (Fin.cons v₀ (Fin.cons v₁ (Fin.cons v₂ fun _ : Fin (n + 1) => .const _ y)))
      (Fin.cons a (Fin.cons (a + b) (Fin.cons b fun _ : Fin (n + 1) => 0)))
      (Fin.cases h₀ (Fin.cases h₁ (Fin.cases h₂ fun _ _ _ => rfl)))
      (Fin.cases c₀ (Fin.cases c₁ (Fin.cases c₂ fun _ => hconst))) (by
        simp [Fin.sum_univ_succ, pow_succ])
    simp only [Fin.sum_univ_succ (n := n + 3), Fin.sum_univ_succ (n := n + 2),
      Fin.sum_univ_succ (n := n + 1), Fin.cons_zero, Fin.cons_succ, hy, smul_zero, sum_const_zero,
      Fin.val_zero, Fin.val_succ, pow_succ, pow_zero, one_smul, add_zero] at h
    generalize φ v₀ = s at h ⊢
    generalize φ v₁ = t at h ⊢
    generalize φ v₂ = r at h ⊢
    revert s t r
    decide
  choose w hw hwy using Layer.exists_change c.toFun c.surjective c.eq_of_homotopic
    (.const (ObSimplex (n + 3)) y)
  refine ⟨⟨⟨fun a => φ (w a), ?_⟩, fun a b => key (hwy a) (hwy _) (hwy b) (hw a) (hw _) (hw b)⟩,
    fun v a hv hc => ?_⟩
  · have h := key (hwy 0) (hwy 0) (hwy 0) (hw 0) (by rw [add_zero]; exact hw 0) (hw 0)
    exact left_eq_add.1 h
  · have h := key (hwy a) hv (fun _ _ => rfl) (hw a) (by rw [add_zero]; exact hc) hconst
    rwa [hy, add_zero] at h

/-- A map of the simplex that is constant on the boundary is a change of the constant map. -/
theorem exists_change_const (c : BoundaryClass Y n A) (y : Y) (v : C(ObSimplex (n + 3), Y))
    (hv : ∀ p : ObSimplex (n + 3), p.weights.support.card ≤ n + 2 → v p = y) :
    ∃ a, Layer.Change c.toFun (.const _ y) v a := by
  classical
  let w (e : Fin (n + 3) → Fin (n + 4)) : C(ObSimplex (n + 3), Y) :=
    if e = (0 : Fin (n + 4)).succAbove then v else .const _ y
  have h0 : IsLayerMap (⊤ : AbstractSimplicialComplex (Fin (n + 4))) (n + 2) fun _ => y :=
    .const y
  obtain ⟨g, hg, hgl, hgt⟩ := exists_extension h0 w fun e _ p hp => by
    by_cases he : e = (0 : Fin (n + 4)).succAbove
    · rw [show w e = v from ite_eq_left he]
      exact hv p hp
    · rw [show w e = .const _ y from ite_eq_right he]
      rfl
  have hid : IsTuple (⊤ : AbstractSimplicialComplex (Fin (n + 4))) id :=
    isTuple_top strictMono_id
  have hfacet (j : Fin (n + 4)) :
      (hg.restrict hid).comp (Layer.facet j) = w j.succAbove := by
    rw [hg.restrict_comp_facet hid j (hid.succAbove j)]
    exact ContinuousMap.ext fun p => hgt _ (hid.succAbove j) p
  refine ⟨_, hg.restrict hid, rfl, fun p => ?_, fun p hp => ?_⟩
  · refine (DFunLike.congr_fun (hfacet 0) p).trans ?_
    rw [show w (0 : Fin (n + 4)).succAbove = v from ite_eq_left rfl]
  · obtain ⟨j, hj⟩ := (mem_rim_iff p.1).1 p.2
    obtain ⟨p', rfl⟩ := Layer.exists_facet j p (by simp [hj])
    refine (DFunLike.congr_fun (hfacet j) p').trans ?_
    have hne : j.succAbove ≠ (0 : Fin (n + 4)).succAbove := fun h => by
      rw [Fin.succAbove_left_injective h] at hj
      exact (Finsupp.mem_support_iff.1 hp) (by rw [Fin.succAbove_left_injective h]; exact hj)
    rw [show w j.succAbove = .const _ y from ite_eq_right hne]
    rfl

end Value

section Extension

variable {F : Type u} [TopologicalSpace F] [LinearOrder F] {Y : Type} [TopologicalSpace Y]

/-- **The inductive extension.** A map on the faces with at most `m + 3` vertices is, up to a change
on the faces with exactly `m + 3` vertices, the restriction of a map on the faces with one more
vertex, on a finer covering, if the cohomology with coefficients in `π_{m+2}(Y)` vanishes in degree
`m + 3`. -/
theorem exists_finer_step [PathConnectedSpace Y] {m : ℕ} {A : Type} [AddCommGroup A]
    (c : BoundaryClass Y m A) (hA : Vanishes F A (m + 3)) (u : PointCovering F)
    {f : StdSimplex ℝ F → Y} (hf : IsLayerMap u.nerve (m + 3) f) :
    ∃ u', u ≤ u' ∧ ∃ f' : StdSimplex ℝ F → Y, IsLayerMap u'.nerve (m + 4) f' ∧
      ∀ w : StdSimplex ℝ F, w.weights.support.card ≤ m + 2 → f' w = f w := by
  classical
  let o (a : Fin (m + 4) → F) : A := if ha : IsTuple u.nerve a then c.toFun (hf.restrict ha) else 0
  have ho (a) (ha : IsTuple u.nerve a) : o a = c.toFun (hf.restrict ha) := dite_eq_left ha
  obtain ⟨u', hu, b, hb⟩ := hA u o fun a ha => by
    refine Eq.trans (sum_congr rfl fun j _ => ?_) (hf.sum_obstruction_eq_zero c ha)
    rw [ho _ (ha.succAbove j)]
  obtain ⟨f', hf', h, -⟩ := IsLayerMap.exists_step c (hf.mono (PointCovering.nerve_anti hu))
    (fun a => -b a) fun a ha => by
      have h := (hb a ha).trans (ho a (ha.anti hu))
      rw [coboundary] at h
      simp only [smul_neg, sum_neg_distrib]
      exact add_neg_eq_zero.2 h.symm
  exact ⟨u', hu, f', hf', h⟩

/-- **Extension over the skeleta.** If cocycles of degree `i + 3` with values in `π_{i+2}(Y)` are
coboundaries on finer coverings for `n ≤ i ≤ r - 4`, then a map on the faces with at most `n + 4`
vertices extends, on a finer covering, to the faces with at most `r` vertices, without a change on
the faces with at most `n + 3` vertices. -/
theorem exists_extension_of_vanishes [SimplyConnectedSpace Y] (y : Y) {n r : ℕ}
    {u : PointCovering F} {f : StdSimplex ℝ F → Y} (hf : IsLayerMap u.nerve (n + 4) f)
    (hV : ∀ i, n ≤ i → i + 4 ≤ r →
      Vanishes F (Additive (HomotopyGroup (Fin (i + 2)) Y y)) (i + 3)) :
    ∃ u', u ≤ u' ∧ ∃ f' : StdSimplex ℝ F → Y, IsLayerMap u'.nerve r f' ∧
      ∀ w : StdSimplex ℝ F, w.weights.support.card ≤ n + 3 → f' w = f w := by
  have hext (t : ℕ) (ht : n + 4 + t ≤ max r (n + 4)) : ∃ u', u ≤ u' ∧ ∃ f' : StdSimplex ℝ F → Y,
      IsLayerMap u'.nerve (n + 4 + t) f' ∧
        ∀ w : StdSimplex ℝ F, w.weights.support.card ≤ n + 3 → f' w = f w := by
    induction t with
    | zero => exact ⟨u, le_rfl, f, hf, fun _ _ => rfl⟩
    | succ t ih =>
      obtain ⟨u', hu, g, hg, hgf⟩ := ih (by omega)
      obtain ⟨m, hm⟩ : ∃ m, m = n + 1 + t := ⟨_, rfl⟩
      obtain ⟨c'⟩ := nonempty_boundaryClass y m
      obtain ⟨u'', hu', f', hf', h'⟩ := exists_finer_step c' (hV m (by omega) (by omega)) u'
        (hg.mono_left (by omega) : IsLayerMap u'.nerve (m + 3) g)
      refine ⟨u'', hu.trans hu', f', hf'.mono_left (by omega), fun w hw => ?_⟩
      exact (h' w (hw.trans (by omega))).trans (hgf w hw)
  obtain ⟨u', hu, f', hf', h⟩ := hext (max r (n + 4) - (n + 4)) (by omega)
  exact ⟨u', hu, f', hf'.mono_left (by omega), h⟩

/-- **Squares of classes and the Hopf invariant.** -/
theorem ringCup_self_eq_zero_of_values {F : Type u} [TopologicalSpace F] [SimplyConnectedSpace Y]
    (y : Y) {n r : ℕ} (hr : n + 2 + (n + 2) = r)
    (hπ : ∀ i, n + 2 ≤ i → i + 2 ≤ r → ∃ k, Nat.card (HomotopyGroup (Fin i) Y y) = 2 ^ k)
    {φ : C(ObSimplex (n + 3), Y) → ZMod 2} (hφ : scob φ = 0) (hy : φ (.const _ y) = 0)
    (hv : ∃ v : C(ObSimplex (n + 3), Y),
      (∀ p : ObSimplex (n + 3), p.weights.support.card ≤ n + 2 → v p = y) ∧ φ v ≠ 0)
    (ψ : C(ObSimplex r, Y) → ZMod 2)
    (hψ : ∀ g : C(Rim r, Y), φ (g.comp (layerFace (by omega) (front hr))) *
      φ (g.comp (layerFace (by omega) (back hr))) =
        ∑ j : Fin (r + 1), (-1 : ℤ) ^ j.val • ψ (g.comp (Layer.facet j)))
    (hF : ∀ i, n + 2 < i → i < r → Subsingleton (Cech.CohomologyGroup (ZMod 2) F i))
    (x : Cech.CohomologyGroup (ZMod 2) F (n + 2)) : ringCup hr x x = 0 := by
  classical
  let _ : LinearOrder F := linearOrderOfSTO WellOrderingRel
  have hV (i : ℕ) (h1 : n + 2 ≤ i) (h2 : i + 1 < r) : Vanishes F (ZMod 2) (i + 1) := by
    have := hF (i + 1) (by omega) h2
    exact vanishes_of_subsingleton
  have hcard (i : ℕ) (h1 : n ≤ i) (h2 : i + 4 ≤ r) :
      ∃ k, Nat.card (Additive (HomotopyGroup (Fin (i + 2)) Y y)) = 2 ^ k :=
    hπ (i + 2) (by omega) (by omega)
  obtain ⟨c⟩ := nonempty_boundaryClass y n
  obtain ⟨ε, hε⟩ := exists_valueHom c y hφ hy
  have hsurj : Function.Surjective ε := by
    obtain ⟨v, hv, h⟩ := hv
    obtain ⟨a, ha⟩ := exists_change_const c y v hv
    have h2 : ε a = 1 := by
      rw [← hε v a hv ha]
      generalize φ v = t at h ⊢
      revert t
      decide
    intro t
    obtain rfl | rfl : t = 0 ∨ t = 1 := by revert t; decide
    · exact ⟨0, map_zero ε⟩
    · exact ⟨a, h2⟩
  -- a lift of a representing cocycle
  obtain ⟨u, s, hs⟩ := exists_representsRing x
  have hker : Vanishes F ε.ker (n + 2 + 1) := by
    obtain ⟨k, hk⟩ := hcard n le_rfl (by omega)
    have : Finite (Additive (HomotopyGroup (Fin (n + 2)) Y y)) :=
      Nat.finite_of_card_ne_zero (by rw [hk]; positivity)
    obtain ⟨l, -, hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1
      ((AddSubgroup.card_addSubgroup_dvd_card ε.ker).trans hk.dvd)
    exact (hV (n + 2) le_rfl (by omega)).of_card_eq_two_pow l _ hl
  obtain ⟨u₁, h₁, z, hz, hzs⟩ := exists_lift ε hsurj hker u s hs.isCocycleOn
  -- the map on the skeleton of dimension `n + 3`
  obtain ⟨f₁, hf₁, hf₁l, hf₁z⟩ := IsLayerMap.exists_step c
    (.const y : IsLayerMap u₁.nerve (n + 3) fun _ => y) z fun a ha => by
      refine (congrArg₂ (· + ·) (c.const_eq_zero y) (hz a ha)).trans (add_zero 0)
  have hval₁ (a : Fin (n + 3) → F) (ha : IsTuple u₁.nerve a) (g : C(ObSimplex (n + 3), Y))
      (hg : ∀ p, g p = f₁ (p.map a)) : φ g = s a := by
    obtain ⟨v, hvf, hvc⟩ := hf₁z a ha
    obtain rfl : g = v := ContinuousMap.ext fun p => (hg p).trans (hvf p).symm
    rw [hε g (z a) (fun p hp => (hg p).trans (hf₁l _ ?_)) hvc, hzs]
    rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg (fun i => p.nonneg i)]
    exact card_image_le.trans hp
  -- the extension to the skeleton of dimension `r - 1`
  obtain ⟨u₂, h₂, f, hf, hff⟩ := exists_extension_of_vanishes y (u := u₁) hf₁ fun i h1 h2 => by
    obtain ⟨k, hk⟩ := hcard i h1 h2
    exact (hV (i + 2) (by omega) (by omega)).of_card_eq_two_pow k _ hk
  -- the primitive of the square
  let b (a : Fin r → F) : ZMod 2 := if ha : IsTuple u₂.nerve a then ψ (hf.face ha) else 0
  have hb (a) (ha : IsTuple u₂.nerve a) : b a = ψ (hf.face ha) := dite_eq_left ha
  have hprim : IsCoboundaryOn u₂ b (cupFun hr s s) := fun a ha => by
    have hφs (e : Fin (n + 3) → Fin (r + 1)) (he : StrictMono e) :
        φ ((hf.restrict ha).comp (layerFace (by omega) e)) = s (a ∘ e) := by
      refine hval₁ _ ((ha.comp he).anti h₂) _ fun p => ?_
      refine (congrArg f (StdSimplex.map_comp p e a).symm).trans (hff _ ?_)
      rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg (fun i => p.nonneg i)]
      exact card_image_le.trans ((card_le_univ _).trans (Fintype.card_fin _).le)
    rw [cupFun, ← hφs _ (strictMono_front hr), ← hφs _ (strictMono_back hr), hψ]
    have : NeZero r := ⟨by omega⟩
    refine sum_congr rfl fun j _ => ?_
    rw [hb _ (ha.comp (Fin.strictMono_succAbove j)), hf.restrict_comp_facet ha j]
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  exact ((hs.ringCup hr hs).mono (h₁.trans h₂)).eq_zero_of_isCoboundaryOn hprim

end Extension

end TopComb.NerveMaps
