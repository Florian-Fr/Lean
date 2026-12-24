module

public import TopComb.CechBorel.DualityCoordinates
public import TopComb.CechBorel.DualitySocle

/-!
# Products with classes that vanish at a fixed point

Bredon, *Introduction to Compact Transformation Groups*, Lemma VII.6.3 (p. 402), for the group
`ℤ_p`. Let `(X, A)` be a Poincaré duality pair over `ℤ_p` of formal dimension `n` with `X` totally
nonhomologous to zero in the Borel construction, let `x` be a fixed point and let `y` be a class of
`Ȟ_G^*(X, A; ℤ_p)` of degree `d < n` with `i^*(y) ≠ 0`. Then there is a class `α` of
`Ȟ_G^*(X, {x}; ℤ_p)` of positive degree with `i^*(α) ≠ 0` such that `w · α y ≠ 0` for every class
`w ≠ 0` of `H^*(BG; ℤ_p)` (`CechBorel.exists_class_vanishing_at_point`). The lemma of the book is
the case `y = ∑ tⁱ l(aᵢ)` and `w = s`, for a cohomology extension `l` of the fibre
(`CechBorel.exists_class_vanishing_at_point_sum`).
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] {A : Set X}

/-- **The product** `Ȟⁱ_G(X, {x}; ℤ_p) × Ȟʲ_G(X, A; ℤ_p) → Ȟⁿ_G(X, A; ℤ_p)`, `i + j = n`. -/
abbrev pointedCup (x : X) {i j n : ℕ} (h : i + j = n) :
    HG p G ({x} : Set X) i →ₗ[ZMod p] HG p G A j →ₗ[ZMod p] HG p G A n :=
  cup (scalarPairing (trivialCoeff G (Fp.{u} p))) Set.univ Set.subset_union_right h

/-- The product with a class that vanishes at a point is the product with its image in
`Ȟ_G^*(X; ℤ_p)`. -/
theorem pointedCup_eq (x : X) {i j n : ℕ} (h : i + j = n) (α : HG p G ({x} : Set X) i)
    (y : HG p G A j) : pointedCup x h α y =
      pairCup h ((cohomologyInRestrict _ i (Set.subset_univ _) (Set.empty_subset _)).hom α) y := by
  have e := cohomologyInMap_cup (α := MonoidHom.id G) (A := Set.univ) (A' := Set.univ)
    (B₃ := A) (B₃' := A) continuous_id (fun _ _ => rfl)
    (scalarPairing (trivialCoeff G (Fp.{u} p))) (scalarPairing (trivialCoeff G (Fp.{u} p)))
    Set.subset_union_right Set.subset_union_right (subset_refl _) (Set.empty_subset ({x} : Set X))
    (subset_refl A) (subset_refl A) (CoeffHom.id _) (CoeffHom.id _) (CoeffHom.id _)
    (fun _ _ => rfl) h α y
  rw [cohomologyInMap_id, cohomologyInMap_id, cohomologyInMap_eq_restrict] at e
  exact e

/-- The class of `BG` on the space `X` is its action on the unit. -/
theorem fromPoint_eq_act {j : ℕ} (w : HBG.{u} p G j) : (fromPoint (X := X) Set.univ j).hom w =
    act Set.univ ∅ (trivialCoeff G (Fp.{u} p)) (add_zero j) w (borelOne (X := X)) :=
  (borelCup_one_right (add_zero j) _).symm

variable [ContinuousConstSMul G X] [T2Space X] (hG : Nat.card G = p)

include hG in
/-- **At a fixed point every equivariant class comes from `BG`.** -/
theorem exists_fromPoint_restrict (x : MulAction.fixedPoints G X) {j : ℕ}
    (b : BorelGroup p G X j) : ∃ w : HBG.{u} p G j,
      (cohomologyInRestrict (trivialCoeff G (Fp.{u} p)) j (Set.subset_univ ({x.1} : Set X))
        (subset_refl ∅)).hom (b - (fromPoint (X := X) Set.univ j).hom w) = 0 := by
  have := finite_of_card hG
  let S : SubMulAction G X := ⟨{x.1}, fun g y hy => by
    obtain rfl : y = x.1 := hy
    exact x.2 g⟩
  have hval : ∀ (g : G) (y : S), (Subtype.val (g • y) : X) = g • (y : X) := fun _ _ => rfl
  have hS : ∀ y : S, y = ⟨x.1, rfl⟩ := fun y => Subtype.ext y.2
  let c : PUnit.{u + 1} → S := fun _ => ⟨x.1, rfl⟩
  have hce : ∀ (g : G) (y : PUnit.{u + 1}), c (g • y) = g • c y := fun g y => (hS _).symm
  let w : HBG.{u} p G j := borelGroupMap continuous_const hce j
    (borelGroupMap (Y := X) continuous_subtype_val hval j b)
  refine ⟨w, ?_⟩
  have hiso := isIso_restrictSubspace S (isClosed_singleton (x := x.1)) (∅ : Set X)
    (Set.empty_subset _) (trivialCoeff G (Fp.{u} p)) j
  refine ((ConcreteCategory.isIso_iff_bijective _).1 hiso).1 (Eq.trans ?_ (map_zero _).symm)
  have e := cohomologyInMap_comp (α := MonoidHom.id G) (β := MonoidHom.id G)
    (f := (Subtype.val : S → X)) (f' := (id : X → X)) (A := Set.univ) (A' := ({x.1} : Set X))
    (A'' := Set.univ) (B := (∅ : Set S)) (B' := (∅ : Set X)) (B'' := (∅ : Set X))
    continuous_subtype_val hval continuous_id (fun _ _ => rfl) continuous_subtype_val hval
    (fun a _ => a.2) subset_rfl (Set.subset_univ _) subset_rfl (Set.subset_univ _) subset_rfl
    (CoeffHom.id (trivialCoeff G (Fp.{u} p))) (CoeffHom.id _) j
  rw [cohomologyInMap_eq_restrict] at e
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) _).symm.trans ?_
  have e₁ := cohomologyInMap_comp (α := MonoidHom.id G) (β := MonoidHom.id G)
    (f := (Subtype.val : S → X)) (f' := fun _ : X => PUnit.unit.{u + 1}) (A := Set.univ)
    (A' := Set.univ) (A'' := Set.univ) (B := (∅ : Set S)) (B' := (∅ : Set X))
    (B'' := (∅ : Set PUnit.{u + 1}))
    continuous_subtype_val hval continuous_const (fun _ _ => rfl) continuous_const
    (fun _ _ => rfl) (Set.subset_univ _) subset_rfl (Set.subset_univ _) (Set.empty_subset _)
    (Set.subset_univ _) (Set.empty_subset _)
    (CoeffHom.id (trivialCoeff G (Fp.{u} p))) (CoeffHom.id _) j
  have hcid : c ∘ (fun _ : S => PUnit.unit.{u + 1}) = id := funext fun y => (hS y).symm
  have e₂ := cohomologyInMap_comp (α := MonoidHom.id G) (β := MonoidHom.id G)
    (f := fun _ : S => PUnit.unit.{u + 1}) (f' := c) (A := Set.univ) (A' := Set.univ)
    (A'' := Set.univ) (B := (∅ : Set S)) (B' := (∅ : Set PUnit.{u + 1})) (B'' := (∅ : Set S))
    continuous_const (fun _ _ => rfl) continuous_const hce continuous_const
    (fun g y => (hS _).trans (hS _).symm) (Set.subset_univ _) (Set.empty_subset _)
    (Set.subset_univ _) (Set.empty_subset _) (Set.subset_univ _) (Set.empty_subset _)
    (CoeffHom.id (trivialCoeff G (Fp.{u} p))) (CoeffHom.id _) j
  have key : ∀ {h : S → S} (hh : Continuous h) (hhe : ∀ (g : G) y, h (g • y) = g • h y)
      (_ : h = id) (z : BorelGroup p G S j), borelGroupMap hh hhe j z = z := by
    rintro _ hh hhe rfl z
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyInMap_id (G := G) (X := S)
      (A := Set.univ) (B := ∅) (ρ := trivialCoeff G (Fp.{u} p)) hh hhe _ _ j)) z
  have e₃ := key (h := c ∘ fun _ : S => PUnit.unit.{u + 1}) continuous_const
    (fun g y => (hS _).trans (hS _).symm) hcid
    (borelGroupMap (Y := X) continuous_subtype_val hval j b)
  have e₄ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e₂)
    (borelGroupMap (Y := X) continuous_subtype_val hval j b)
  have e₅ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e₁) w
  refine (map_sub (borelGroupMap (p := p) (Y := X) continuous_subtype_val hval j) _ _).trans
    (sub_eq_zero.2 ?_)
  exact e₃.symm.trans (e₄.trans e₅)

variable {n : ℕ} (hP : IsPoincareDualityPair (ZMod p) X A n) (hA : ∀ g : G, g • A ⊆ A)
  (hT : TotallyNonhomologous (G := G) p (∅ : Set X))

include hG hP hA hT in
/-- **Products with classes that vanish at a fixed point**: for a class `y` of `Ȟ_G^*(X, A; ℤ_p)` of
degree `d < n` with `i^*(y) ≠ 0` and a fixed point `x` there is a class `α` of
`Ȟ_G^{n−d}(X, {x}; ℤ_p)` with `i^*(α) ≠ 0`, `i^*(α y) ≠ 0` and `w · α y ≠ 0` for every class `w ≠ 0`
of `H^*(BG; ℤ_p)`. -/
theorem exists_class_vanishing_at_point (x : MulAction.fixedPoints G X) {d : ℕ} (hd : d < n)
    (y : HG p G A d) (hy : (toCech (G := G) A (Fp.{u} p) d).hom y ≠ 0) :
    ∃ (j : ℕ) (_ : 0 < j) (h : j + d = n) (α : HG p G ({x.1} : Set X) j),
      (toCech (G := G) ({x.1} : Set X) (Fp.{u} p) j).hom α ≠ 0 ∧
      (toCech (G := G) A (Fp.{u} p) n).hom (pointedCup x.1 h α y) ≠ 0 ∧
      ∀ (a m : ℕ) (h' : a + n = m) (w : HBG.{u} p G a), w ≠ 0 →
        act Set.univ A (trivialCoeff G (Fp.{u} p)) h' w (pointedCup x.1 h α y) ≠ 0 := by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} p hG
  choose l hl using fun i => exists_section (totallyNonhomologous_pair hG hP hA hT i)
  obtain ⟨j, h, v, hv⟩ := hP.exists_pairCup_ne_zero hy
  have hj : 0 < j := by omega
  obtain ⟨b, rfl⟩ := hT j v
  obtain ⟨c, hc⟩ := exists_fromPoint_restrict hG x b
  have hx : ∀ g : G, g • ({x.1} : Set X) ⊆ {x.1} := by
    rintro g _ ⟨_, rfl, rfl⟩
    exact x.2 g
  obtain ⟨α, hα⟩ := (exact_restrict_restrict (trivialCoeff G (Fp.{u} p)) (Set.subset_univ _)
    (Set.empty_subset _) hx j _).1 hc
  have h₁ : (toCech (G := G) (∅ : Set X) (Fp.{u} p) j).hom
      ((cohomologyInRestrict _ j (Set.subset_univ _) (Set.empty_subset _)).hom α) =
        (toCech (G := G) (∅ : Set X) (Fp.{u} p) j).hom b := by
    rw [hα, map_sub, fromPoint_eq_act]
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [toCech_act_succ hG smul_empty_subset, sub_zero]
  have h₂ : (toCech (G := G) A (Fp.{u} p) n).hom (pointedCup x.1 h α y) ≠ 0 := by
    rw [pointedCup_eq, toCech_pairCup, h₁]
    exact hv
  refine ⟨j, hj, h, α, fun h0 => ?_, h₂, fun a m h' w hw h0 => ?_⟩
  · have e := toCech_pairPull (p := p) (A := ({x.1} : Set X)) (B := (∅ : Set X))
      (f := (id : X → X)) continuous_id (fun (g : G) _ => rfl) (Set.empty_subset _) α
    rw [h0, map_zero, pairPull, cohomologyInMap_eq_restrict, h₁] at e
    refine hv ?_
    rw [e, map_zero, LinearMap.zero_apply]
  · obtain ⟨κ, rfl⟩ := exists_smul_eq_of_finrank_eq_one (finrank_HBG p hG a) (W.ne_zero a) w
    have hκ : κ ≠ 0 := fun h => hw (by rw [h, zero_smul])
    rw [map_smul, LinearMap.smul_apply] at h0
    have e := congrArg (coord W hG hA l hl n m) ((smul_eq_zero.1 h0).resolve_left hκ)
    rw [coord_act W hG hA l hl h' le_rfl, coord_self, map_zero,
      wSign_eq_one (.inr (.inr (by simp))), one_smul] at e
    exact h₂ e

variable (l : ∀ i, PairGroup (ZMod p) X A i →ₗ[ZMod p] HG p G A i)
  (hl : ∀ i x, (toCech (G := G) A (Fp.{u} p) i).hom (l i x) = x)

include hG hA hl in
/-- The restriction of `∑ wᵢ · l(aᵢ)` to the fibre is `a₀`, if `w₀` acts as the identity and the
degrees of the classes `wᵢ` of `BG` are positive for `i > 0`. -/
theorem toCech_sum_act {d N : ℕ} (m e : ℕ → ℕ) (he : ∀ i ≤ N, m i + e i = d)
    (hm : ∀ i > 0, 0 < m i) (w : ∀ i, HBG.{u} p G (m i)) (hw : ∀ (h : m 0 + e 0 = e 0) z,
      act Set.univ A (trivialCoeff G (Fp.{u} p)) h (w 0) z = z)
    (a : ∀ i, PairGroup (ZMod p) X A (e i)) (h₀ : e 0 = d) :
    (toCech (G := G) A (Fp.{u} p) d).hom (∑ i : Fin (N + 1),
      act Set.univ A (trivialCoeff G (Fp.{u} p)) (he i (Nat.lt_succ_iff.1 i.2)) (w i)
        (l (e i) (a i))) = h₀ ▸ a 0 := by
  rw [Fin.sum_univ_succ, map_add, map_sum, Finset.sum_eq_zero, add_zero]
  · subst h₀
    exact (congrArg _ (hw _ _)).trans (hl _ _)
  · intro i _
    have key : ∀ {m₀ : ℕ} (_ : 0 < m₀) (w : HBG.{u} p G m₀) {r : ℕ} (h' : m₀ + r = d)
        (z : HG p G A r), (toCech (G := G) A (Fp.{u} p) d).hom
          (act Set.univ A (trivialCoeff G (Fp.{u} p)) h' w z) = 0 := by
      intro m₀ h w r h' z
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      exact toCech_act_succ hG hA _ w z
    exact key (hm _ (Nat.succ_pos _)) _ _ _

variable (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)

/-- **The class `∑ᵢ tⁱ l(aᵢ)`** of degree `d`, for classes `aᵢ ∈ Ȟ^{d−2i}(X, A; ℤ_p)`, `2 i ≤ d`. -/
def tSum (d : ℕ) (a : ∀ i, PairGroup (ZMod p) X A (d - 2 * i)) : HG p G A d :=
  ∑ i : Fin (d / 2 + 1), act Set.univ A (trivialCoeff G (Fp.{u} p))
    (by have := i.2; omega : 2 * (i : ℕ) + (d - 2 * i) = d) (tPow p hG g hg i) (l _ (a i))

/-- **The class `∑ᵢ wᵢ l(aᵢ)`** of degree `d`, for classes `aᵢ ∈ Ȟ^{d−i}(X, A; ℤ_p)`, `i ≤ d`, and
the generators `wᵢ` of `Hⁱ(BG; ℤ_p)`. For `p = 2` they are the powers of the generator `w₁`. -/
def wSum (W : ClassifyingGenerators.{u} p G) (d : ℕ)
    (a : ∀ i, PairGroup (ZMod p) X A (d - i)) : HG p G A d :=
  ∑ i : Fin (d + 1), act Set.univ A (trivialCoeff G (Fp.{u} p))
    (by have := i.2; omega : (i : ℕ) + (d - i) = d) (W.w i) (l _ (a i))

include hP hA hT hl in
/-- **Lemma VII.6.3** (Bredon, *Introduction to Compact Transformation Groups*, p. 402), for the
group `ℤ_p`. Let `(X, A)` be a Poincaré duality pair over `ℤ_p` of formal dimension `n` with an
action of a group `G` of prime order `p`, `A` invariant, such that `X` is totally nonhomologous to
zero in the Borel construction, and let `x` be a fixed point. Let `l` be a cohomology extension of
the fibre for `(X, A)` and let `∑ tⁱ l(aᵢ)` be a homogeneous class with `a₀ ≠ 0` and `deg a₀ < n`.
Then there is a class `α ∈ Ȟ_G^*(X, {x}; ℤ_p)` of positive degree with
`0 ≠ i^*(α) ∈ Ȟ^*(X, {x}; ℤ_p)` such that `α ∑ tⁱ l(aᵢ)` and `s α ∑ tⁱ l(aᵢ)` are not zero. Here
`s ∈ H¹(BG; ℤ_p)` and `t ∈ H²(BG; ℤ_p)` are the generators; the prime `p` may be two. -/
theorem exists_class_vanishing_at_point_sum (x : MulAction.fixedPoints G X) {d : ℕ} (hd : d < n)
    (a : ∀ i, PairGroup (ZMod p) X A (d - 2 * i)) (ha : a 0 ≠ 0) :
    ∃ (j : ℕ) (_ : 0 < j) (h : j + d = n) (α : HG p G ({x.1} : Set X) j),
      (toCech (G := G) ({x.1} : Set X) (Fp.{u} p) j).hom α ≠ 0 ∧
      pointedCup x.1 h α (tSum hG l g hg d a) ≠ 0 ∧
      act Set.univ A (trivialCoeff G (Fp.{u} p)) (rfl : 1 + n = 1 + n) (sOne p hG g hg)
        (pointedCup x.1 h α (tSum hG l g hg d a)) ≠ 0 := by
  obtain ⟨j, hj, h, α, h₁, h₂, h₃⟩ := exists_class_vanishing_at_point hG hP hA hT x hd
    (tSum hG l g hg d a) (by
      have e := toCech_sum_act hG hA l hl (N := d / 2) (fun i => 2 * i) (fun i => d - 2 * i)
        (fun i hi => by omega) (fun i hi => by omega)
        (fun i => tPow p hG g hg i) (fun _ z => one_act z) a rfl
      exact fun h => ha (e.symm.trans h))
  exact ⟨j, hj, h, α, h₁, fun h0 => h₂ (by rw [h0, map_zero]),
    h₃ 1 _ rfl _ (sOne_ne_zero p hG g hg)⟩

include hG hP hA hT hl in
/-- **Lemma VII.6.3 for `p = 2`** (Bredon, *Introduction to Compact Transformation Groups*,
p. 402): the statement without the class `s`, for a homogeneous class `∑ tⁱ l(aᵢ)` with the
generator `t = w₁` of `H¹(BG; ℤ₂)` and its powers `tⁱ = wᵢ`. The statement holds for every prime and
the generators `wᵢ` of `Hⁱ(BG; ℤ_p)`. -/
theorem exists_class_vanishing_at_point_wSum (W : ClassifyingGenerators.{u} p G)
    (x : MulAction.fixedPoints G X) {d : ℕ} (hd : d < n)
    (a : ∀ i, PairGroup (ZMod p) X A (d - i)) (ha : a 0 ≠ 0) :
    ∃ (j : ℕ) (_ : 0 < j) (h : j + d = n) (α : HG p G ({x.1} : Set X) j),
      (toCech (G := G) ({x.1} : Set X) (Fp.{u} p) j).hom α ≠ 0 ∧
      pointedCup x.1 h α (wSum l W d a) ≠ 0 := by
  obtain ⟨j, hj, h, α, h₁, h₂, -⟩ := exists_class_vanishing_at_point hG hP hA hT x hd
    (wSum l W d a) (by
      have e := toCech_sum_act hG hA l hl (N := d) (fun i => i) (fun i => d - i)
        (fun i hi => by omega) (fun i hi => hi) W.w
        (fun _ z => by rw [W.w_zero]; exact one_act z) a rfl
      exact fun h => ha (e.symm.trans h))
  exact ⟨j, hj, h, α, h₁, fun h0 => h₂ (by rw [h0, map_zero])⟩

end TopComb.CechBorel
