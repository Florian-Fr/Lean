module

public import TopComb.BrieskornFibres.CyclicForms
public import TopComb.BrieskornFibres.GeneratingClass
public import TopComb.FramedManifolds.AcyclicFibre

@[expose] public section

/-!
# The intersection form of a Brieskorn fibre

Let `V` be the compact fibre of `f = x_u³ + x_v^q + ∑ zⱼ²`, `q = 6j - 1`, in `m + 2` variables, `m`
odd, so that `dim V = 2(m + 1)` is divisible by `4`.

* `TopComb.BrieskornFibres.pairPull_rootMap_eq`: roots of unity on a coordinate with an exponent
  prime to the others act as the identity on `H^{2m+2}(V, ∂V; ℝ)`.
* `TopComb.BrieskornFibres.pairCup_eq_zero_of_cover`: the product of two relative classes that
  come from open neighbourhoods `D`, `D'` of `∂V` with `D ∪ D' = V` is zero.
* `TopComb.BrieskornFibres.pairIndex_fibre`: if a functional `μ` of `H^{2m+2}(V, ∂V; ℝ)` gives a
  nondegenerate form `μ(x ⌣ y)` on `H^{m+1}(V, ∂V; ℝ)`, then the index of the form is `8j` or
  `-8j`.
-/

noncomputable section

open Set Function Topology ContinuousMap TopComb.FramedManifolds TopComb.InvolutionSignature Module

open TopComb.Brieskorn

open scoped Real Manifold ContDiff

namespace TopComb.BrieskornFibres

/-! ### Naturality of the connecting map -/

section Pairs

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}

/-- **The connecting map is natural.** -/
theorem pairPull_connecting (f : C(X, Y)) (hf : MapsTo f A B) (i : ℕ) (b : AbsH ℝ B i) :
    pairPull f hf (i + 1) (connecting B i b) = connecting A i
      (absPull (⟨hf.restrict, f.continuous.restrict hf⟩ : C(A, B)) i b) := by
  have h : TopPair.Hom.snd (TopPair.ofSubsetMap (TopCat.ofHom f) hf) =
      TopCat.ofHom ⟨hf.restrict, f.continuous.restrict hf⟩ :=
    TopCat.ext fun x => Subtype.ext (TopPair.ofSubsetMap_snd_apply _ _ _)
  have h₁ := TopPair.singularCohomologyδ_naturality (k := ℝ) (R := ModuleCat.of ℝ ℝ)
    (M := ModuleCat.of ℝ ℝ) (TopPair.ofSubsetMap (TopCat.ofHom f) hf) i (i + 1) rfl
  rw [h] at h₁
  exact CategoryTheory.ConcreteCategory.congr_hom h₁ b

/-- **A map that is homotopic to the identity on the subspace** acts as the identity on the relative
cohomology in the degrees where the absolute cohomology vanishes. -/
theorem pairPull_eq_self_of_homotopic {f : C(X, X)} (hf : MapsTo f A A)
    (h : (⟨hf.restrict, f.continuous.restrict hf⟩ : C(A, A)).Homotopic (ContinuousMap.id A)) {i : ℕ}
    [Subsingleton (AbsH ℝ X (i + 1))] (x : PairH ℝ X A (i + 1)) : pairPull f hf (i + 1) x = x := by
  obtain ⟨b, rfl⟩ := exists_connecting_eq A (Subsingleton.elim (toAbs A (i + 1) x) 0)
  rw [pairPull_connecting, absPull_eq_of_homotopy h.some, absPull_id]

/-- **The product of classes with a cover**: if `x` and `y` come from the open sets `D`, `D'` with
`D ∪ D' = X`, then `x ⌣ y = 0` in the cohomology of `(X, Z)`, for `Z` in an open set `A` that is
contained in `D` and `D'`. -/
theorem pairCup_eq_zero_of_cover {A D D' Z : Set X} (hA : IsOpen A) (hD : IsOpen D)
    (hD' : IsOpen D') (hAD : A ⊆ D) (hAD' : A ⊆ D') (hU : D ∪ D' = univ) (hZ : Z ⊆ A)
    {p q n : ℕ} (h : p + q = n) (x : PairH ℝ X D p) (y : PairH ℝ X D' q) :
    pairCup Z h (res (hZ.trans hAD) p x) (res (hZ.trans hAD') q y) = 0 := by
  have h₁ : relCup hD hD' hU.ge h x y = 0 := (subsingleton_pairH_univ n).elim _ _
  have h₂ := res_relCup hA hA (Z₀ := A) subset_union_left hD hD' hU.ge h hAD hAD'
    (subset_univ A) x y
  rw [h₁, map_zero, relCup_self] at h₂
  have h₃ := pairPull_pairCup (ContinuousMap.id X) (mapsTo_id_of_subset hZ) h (res hAD p x)
    (res hAD' q y)
  rw [← h₂, map_zero] at h₃
  exact (congrArg₂ (fun s t => pairCup Z h s t) (res_res hZ hAD p x)
    (res_res hZ hAD' q y)).symm.trans h₃.symm

end Pairs

/-! ### Roots of unity on the boundary -/

section Roots

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ} [hz : ∀ i, NeZero (a i)] {n : ℕ}
  [hn : Fact (2 * Fintype.card ι = n + 3)]

omit [DecidableEq ι] in
theorem mapsTo_rootMap (c : rootFamily a) : MapsTo (rootMap c) ((𝓡∂ (n + 1)).boundary (Fibre a))
    ((𝓡∂ (n + 1)).boundary (Fibre a)) := fun x hx => by
  rw [mem_boundary_iff] at hx ⊢
  rwa [val_rootMap, poly_diagMul]

/-- **Roots of unity on a coordinate with an exponent prime to the others** act as the identity on
the top relative cohomology. -/
theorem pairPull_coordRoot_eq {k : ι} (hk : ∀ j, j ≠ k → Nat.Coprime (a k) (a j))
    [Subsingleton (AbsH ℝ (Fibre a) (n + 1))] {ζ : ℂ} (hζ : ζ ^ a k = 1)
    (x : PairH ℝ (Fibre a) ((𝓡∂ (n + 1)).boundary (Fibre a)) (n + 1)) :
    pairPull (rootMap (coordRoot a k hζ)) (mapsTo_rootMap _) (n + 1) x = x := by
  refine pairPull_eq_self_of_homotopic (mapsTo_rootMap _) ?_ x
  let r : CoordRoots a k := rootsOfUnity.mkOfPowEq ζ hζ
  have hr : r.val = ζ := rfl
  let φ : Brieskorn a ≃ₜ ↥((𝓡∂ (n + 1)).boundary (Fibre a)) := boundaryDiffeomorph.toHomeomorph
  let φ₁ : C(Brieskorn a, ↥((𝓡∂ (n + 1)).boundary (Fibre a))) := ⟨φ, φ.continuous⟩
  let φ₂ : C(↥((𝓡∂ (n + 1)).boundary (Fibre a)), Brieskorn a) := ⟨φ.symm, φ.symm.continuous⟩
  have h := ((ContinuousMap.Homotopic.refl φ₁).comp (homotopic_smul hk r)).comp
    (ContinuousMap.Homotopic.refl φ₂)
  have h₁ : (φ₁.comp (ContinuousMap.id (Brieskorn a))).comp φ₂ =
      ContinuousMap.id _ := ContinuousMap.ext fun y => φ.apply_symm_apply y
  rw [h₁] at h
  refine Homotopic.symm (h.trans ?_)
  refine Eq.subst (motive := fun f => Homotopic f _) (ContinuousMap.ext fun y => Subtype.ext ?_)
    (Homotopic.refl _)
  refine Fibre.ext (PiLp.ext fun i => ?_)
  change (if i = k then ζ else 1) * y.1.val i = (if i = k then r.val * y.1.val i else y.1.val i)
  rw [hr]
  split_ifs
  · rfl
  · exact one_mul _

variable {u v : ι} {p q : ℕ} [NeZero p] [NeZero q] {huv : u ≠ v} {hu : a u = p} {hv : a v = q}

omit [Fintype ι] hz in
theorem pairRoot_eq_mul (g : ZMod p × ZMod q) : pairRoot a huv hu hv g =
    coordRoot a v (ζ := (ZMod.toCircle g.2 : Circle)) (hv ▸ toCircle_pow g.2) *
      coordRoot a u (ζ := (ZMod.toCircle g.1 : Circle)) (hu ▸ toCircle_pow g.1) := by
  refine Subtype.ext (funext fun i => ?_)
  change (if i = u then _ else if i = v then _ else (1 : ℂ)) =
    (if i = v then _ else 1) * (if i = u then _ else (1 : ℂ))
  by_cases h₁ : i = u
  · have h₂ : i ≠ v := h₁ ▸ huv
    simp [h₁, huv]
  · by_cases h₂ : i = v
    · simp [h₂, huv.symm]
    · simp [h₁, h₂]

/-- **The group `ℤ/p × ℤ/q` acts trivially** on the top relative cohomology. -/
theorem pairPull_pairRoot_eq (hku : ∀ j, j ≠ u → Nat.Coprime (a u) (a j))
    (hkv : ∀ j, j ≠ v → Nat.Coprime (a v) (a j)) [Subsingleton (AbsH ℝ (Fibre a) (n + 1))]
    (g : ZMod p × ZMod q) (x : PairH ℝ (Fibre a) ((𝓡∂ (n + 1)).boundary (Fibre a)) (n + 1)) :
    pairPull (rootMap (pairRoot a huv hu hv g)) (mapsTo_rootMap _) (n + 1) x = x := by
  have h := (congrArg _ (pairPull_coordRoot_eq hkv
    (hv ▸ toCircle_pow g.2 : ((ZMod.toCircle g.2 : Circle) : ℂ) ^ a v = 1) x)).trans
      (pairPull_coordRoot_eq hku
        (hu ▸ toCircle_pow g.1 : ((ZMod.toCircle g.1 : Circle) : ℂ) ^ a u = 1) x)
  rw [pairPull_pairPull] at h
  refine Eq.trans ?_ h
  refine LinearMap.congr_fun (pairPull_congr ?_ _ _ _) x
  rw [rootMap_comp, pairRoot_eq_mul]

end Roots

/-! ### The form -/

section Form

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ} [hz : ∀ i, NeZero (a i)] {n : ℕ}
  [hn : Fact (2 * Fintype.card ι = n + 3)] {u v : ι} {p q : ℕ} [NeZero p] [NeZero q]

omit [DecidableEq ι] in
theorem boundary_subset_nearSet (ha : ∀ i, 2 ≤ a i) :
    (𝓡∂ (n + 1)).boundary (Fibre a) ⊆ nearSet ha := fun x hx => by
  change 3 * (poly a x.val).re < _
  rw [(mem_boundary_iff x).1 hx, mul_zero]
  exact lowerBound_pos ha

/-- **The products `c ⌣ g^* c` that vanish**, `g = (α, β)`: all of them, unless `α` and `β` are
the classes of integers `A, B ∈ {-1, 0, 1}` with `|A - B| ≤ 1`. -/
theorem pairCup_difference_eq_zero (huv : u ≠ v) (hu : a u = p) (hv : a v = q) (ha : ∀ i, 2 ≤ a i)
    (hp : 3 ≤ p) (hq : 3 ≤ q) (g : ZMod p × ZMod q)
    (hg : ¬∃ A B : ℤ, (A : ZMod p) = g.1 ∧ (B : ZMod q) = g.2 ∧ (-1 ≤ A ∧ A ≤ 1) ∧
      (-1 ≤ B ∧ B ≤ 1) ∧ A - B ≤ 1 ∧ B - A ≤ 1) {N d : ℕ} (h : N + N = d)
    (c : PairH ℝ (Fibre a) (vanishSet u v ha) N) :
    let c' := res ((boundary_subset_nearSet (n := n) ha).trans (nearSet_subset ha)) N c
    pairCup ((𝓡∂ (n + 1)).boundary (Fibre a)) h c'
      (pairPull (rootMap (pairRoot a huv hu hv g)) (mapsTo_rootMap _) N c') = 0 := by
  intro c'
  set f := rootMap (pairRoot a huv hu hv g)
  have hf : MapsTo f (f ⁻¹' vanishSet u v ha) (vanishSet u v ha) := fun _ hx => hx
  have hA' : nearSet ha ⊆ f ⁻¹' vanishSet u v ha := fun x hx => nearSet_subset ha (by
    change 3 * (poly a (f x).val).re < _
    rwa [val_rootMap, poly_diagMul])
  have hU : vanishSet u v ha ∪ f ⁻¹' vanishSet u v ha = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_contra hx
    rw [mem_union, not_or] at hx
    obtain ⟨φ, h₁, h₂, h₃⟩ := exists_phase_of_notMem ha hx.1
    obtain ⟨φ', h₁', h₂', h₃'⟩ := exists_phase_of_notMem ha hx.2
    exact hg (exists_int_of_phases hp hq h₁ h₂ h₁' h₂' g h₃ h₃')
  have h₁ := pairCup_eq_zero_of_cover (isOpen_nearSet ha) (isOpen_vanishSet ha)
    ((isOpen_vanishSet ha).preimage f.continuous) (nearSet_subset ha) hA' hU
    (boundary_subset_nearSet (n := n) ha) h c (pairPull f hf N c)
  rw [res_pairPull] at h₁
  refine Eq.trans ?_ h₁
  exact congrArg _ (pairPull_res f (mapsTo_rootMap _) _ N c)

variable {m : ℕ}

/-- The class `g^* c`. -/
def rootClass (huv : u ≠ v) (hu : a u = p) (hv : a v = q) {N : ℕ}
    (c : PairH ℝ (Fibre a) ((𝓡∂ (n + 1)).boundary (Fibre a)) N) (g : ZMod p × ZMod q) :
    PairH ℝ (Fibre a) ((𝓡∂ (n + 1)).boundary (Fibre a)) N :=
  pairPull (rootMap (pairRoot a huv hu hv g)) (mapsTo_rootMap _) N c

theorem pairPull_rootClass {huv : u ≠ v} {hu : a u = p} {hv : a v = q} {N : ℕ}
    (c : PairH ℝ (Fibre a) ((𝓡∂ (n + 1)).boundary (Fibre a)) N) (g g' : ZMod p × ZMod q) :
    pairPull (rootMap (pairRoot a huv hu hv g)) (mapsTo_rootMap _) N (rootClass huv hu hv c g') =
      rootClass huv hu hv c (g + g') := by
  refine (pairPull_pairPull _ _ _ _ N c).trans (LinearMap.congr_fun (pairPull_congr ?_ _ _ N) c)
  rw [rootMap_comp, ← pairRoot_add, add_comm]

/-- **Invariance**: `μ(g^* c ⌣ g'^* c) = μ(c ⌣ (g' - g)^* c)`. -/
theorem pairCup_rootClass {huv : u ≠ v} {hu : a u = p} {hv : a v = q}
    (hku : ∀ j, j ≠ u → Nat.Coprime (a u) (a j)) (hkv : ∀ j, j ≠ v → Nat.Coprime (a v) (a j))
    [Subsingleton (AbsH ℝ (Fibre a) (n + 1))] {N : ℕ} (h : N + N = n + 1)
    (c : PairH ℝ (Fibre a) ((𝓡∂ (n + 1)).boundary (Fibre a)) N) (g g' : ZMod p × ZMod q) :
    pairCup _ h (rootClass huv hu hv c g) (rootClass huv hu hv c g') =
      pairCup _ h (rootClass huv hu hv c 0) (rootClass huv hu hv c (g' - g)) := by
  have h₁ := pairPull_pairCup (rootMap (pairRoot a huv hu hv g)) (mapsTo_rootMap (n := n) _) h
    (rootClass huv hu hv c 0) (rootClass huv hu hv c (g' - g))
  rw [pairPull_pairRoot_eq hku hkv, pairPull_rootClass, pairPull_rootClass, add_zero,
    add_sub_cancel] at h₁
  exact h₁.symm

theorem rootClass_zero {huv : u ≠ v} {hu : a u = p} {hv : a v = q} {N : ℕ}
    (c : PairH ℝ (Fibre a) ((𝓡∂ (n + 1)).boundary (Fibre a)) N) :
    rootClass huv hu hv c 0 = c := by
  refine (LinearMap.congr_fun (pairPull_congr ?_ _ (mapsTo_id _) N) c).trans
    (pairPull_id (mapsTo_id _) N c)
  rw [pairRoot_zero, rootMap_one]

theorem toAbs_rootClass {huv : u ≠ v} {hu : a u = p} {hv : a v = q} {N : ℕ}
    (c : PairH ℝ (Fibre a) ((𝓡∂ (n + 1)).boundary (Fibre a)) N) (g : ZMod p × ZMod q) :
    toAbs _ N (rootClass huv hu hv c g) = rootRep a N (pairRoot a huv hu hv g) (toAbs _ N c) :=
  toAbs_pairPull _ _ N c

/-- **Symmetry** of the products of classes that come from an open neighbourhood, in even
degrees. -/
theorem pairCup_comm_of_res {X : Type} [TopologicalSpace X] {A Z : Set X} (hA : IsOpen A)
    (hZ : Z ⊆ A) {N d : ℕ} (hN : Even N) (h : N + N = d) (x y : PairH ℝ X A N) :
    pairCup Z h (res hZ N x) (res hZ N y) = pairCup Z h (res hZ N y) (res hZ N x) := by
  have h₁ (x y : PairH ℝ X A N) :
      pairCup Z h (res hZ N x) (res hZ N y) = res hZ d (pairCup A h x y) :=
    (pairPull_pairCup (ContinuousMap.id X) (mapsTo_id_of_subset hZ) h x y).symm
  rw [h₁, h₁, ← relCup_self hA subset_union_left, ← relCup_self hA subset_union_left,
    relCup_comm hA hA subset_union_left subset_union_left h h y x, (hN.mul_right N).neg_one_pow,
    one_smul]

/-- **The sum over a cyclic group**, in terms of powers. -/
theorem sum_zmod_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ZMod p → M) :
    ∑ α, f α = ∑ i ∈ Finset.range p, f i := by
  symm
  refine Finset.sum_bij (fun i _ => (i : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_
    fun _ _ => rfl
  · intro i hi k hk hik
    exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).1 hik)
      (Finset.mem_range.1 hi) (Finset.mem_range.1 hk)
  · exact fun α _ => ⟨α.val, Finset.mem_range.2 α.val_lt, ZMod.natCast_zmod_val α⟩

include hn in
/-- **The sums over the two factors** of the operators are zero in positive degrees. -/
theorem sum_rootRep_pairRoot [Nonempty (Brieskorn a)] {huv : u ≠ v} {hu : a u = p} {hv : a v = q}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (j : ℕ) (x : AbsH ℝ (Fibre a) (j + 1)) :
    (∀ β, ∑ α, rootRep a (j + 1) (pairRoot a huv hu hv (α, β)) x = 0) ∧
      ∀ α, ∑ β, rootRep a (j + 1) (pairRoot a huv hu hv (α, β)) x = 0 := by
  have hprim {r : ℕ} [NeZero r] (hr : 2 ≤ r) :
      IsPrimitiveRoot ((ZMod.toCircle (1 : ZMod r) : Circle) : ℂ) r := by
    have h := Complex.isPrimitiveRoot_exp r (NeZero.ne r)
    have : Fact (1 < r) := ⟨hr⟩
    rw [toCircle_eq_exp, ZMod.val_one]
    convert h using 2
    push_cast
    ring
  have hpow {r : ℕ} [NeZero r] (i : ℕ) :
      ((ZMod.toCircle (i : ZMod r) : Circle) : ℂ) = (ZMod.toCircle (1 : ZMod r) : Circle) ^ i := by
    rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_one]
  have key {k : ι} {r : ℕ} [NeZero r] (hr : 2 ≤ r) (hk : a k = r) (f : ZMod r → rootFamily a)
      (d : rootFamily a) (hf : ∀ α, f α = d * coordRoot a k (ζ := (ZMod.toCircle α : Circle))
        (hk ▸ toCircle_pow α)) : ∑ α, rootRep a (j + 1) (f α) x = 0 := by
    have h₁ := sum_rootRep_pow_eq_zero (n := n) (a := a) k
      (ζ := (ZMod.toCircle (1 : ZMod r) : Circle)) (by rw [hk]; exact hprim hr) j
    rw [sum_zmod_eq_sum_range, ← LinearMap.zero_apply (σ₁₂ := RingHom.id ℝ) x,
      ← mul_zero (rootRep a (j + 1) d), ← h₁, Finset.mul_sum, LinearMap.sum_apply,
      show Finset.range (a k) = Finset.range r from congrArg _ hk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_pow, ← map_mul, hf]
    congr 3
    refine Subtype.ext (funext fun l => ?_)
    change (if l = k then _ else (1 : ℂ)) = (if l = k then _ else (1 : ℂ)) ^ i
    split_ifs
    · exact hpow i
    · exact (one_pow i).symm
  refine ⟨fun β => ?_, fun α => ?_⟩
  · refine key hp hu (fun α => pairRoot a huv hu hv (α, β))
      (coordRoot a v (ζ := (ZMod.toCircle β : Circle)) (hv ▸ toCircle_pow β)) fun α => ?_
    exact pairRoot_eq_mul (α, β)
  · refine key hq hv (fun β => pairRoot a huv hu hv (α, β))
      (coordRoot a u (ζ := (ZMod.toCircle α : Circle)) (hu ▸ toCircle_pow α)) fun β => ?_
    exact (pairRoot_eq_mul (α, β)).trans (mul_comm _ _)

end Form

/-! ### The index -/

section Index

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ} [hz : ∀ i, NeZero (a i)] {n : ℕ}
  [hn : Fact (2 * Fintype.card ι = n + 3)] {u v : ι} {q m : ℕ} [NeZero q]

include hn in
/-- The cohomology of the fibre in the top degree is zero. -/
theorem subsingleton_absH_top [Nonempty (Brieskorn a)] (hm : Fintype.card ι = m + 2) (huv : u ≠ v)
    (hu : a u = 3) (h₂ : ∀ j, j ≠ u → j ≠ v → a j = 2) :
    Subsingleton (AbsH ℝ (Fibre a) (n + 1)) := by
  obtain ⟨hf, hd⟩ := finrank_absH_fibre (n := n) hm huv hu h₂ n
  rw [ite_eq_right (by have := hn.out; omega)] at hd
  exact finrank_zero_iff.1 hd

omit [Fintype ι] hz hn [NeZero q] in
theorem coprime_left (hu : a u = 3) (hv : a v = q) {j : ℕ} (hq : q + 1 = 6 * j)
    (h₂ : ∀ j, j ≠ u → j ≠ v → a j = 2) (i : ι) (hi : i ≠ u) : Nat.Coprime (a u) (a i) := by
  rw [hu]
  by_cases h : i = v
  · rw [h, hv, Nat.prime_three.coprime_iff_not_dvd]
    omega
  · rw [h₂ i hi h]
    decide

omit [Fintype ι] hz hn [NeZero q] in
theorem coprime_right (huv : u ≠ v) (hu : a u = 3) (hv : a v = q) {j : ℕ} (hq : q + 1 = 6 * j)
    (h₂ : ∀ j, j ≠ u → j ≠ v → a j = 2) (i : ι) (hi : i ≠ v) : Nat.Coprime (a v) (a i) := by
  by_cases h : i = u
  · rw [h]
    exact (coprime_left hu hv hq h₂ v huv.symm).symm
  · rw [hv, h₂ i h hi, Nat.coprime_two_right, Nat.odd_iff]
    omega

include hn in
/-- **The index of the fibre** of `x_u³ + x_v^{6j - 1} + ∑ zⱼ²` in `m + 2` variables, `m` odd: if
the form `μ(x ⌣ y)` on `H^{m+1}(V, ∂V; ℝ)` is nondegenerate, then its index is `8j` or `-8j`. -/
theorem pairIndex_fibre [Nonempty (Brieskorn a)] (hm : Fintype.card ι = m + 2) (hmo : Odd m)
    (huv : u ≠ v) (hu : a u = 3) (hv : a v = q) {j : ℕ} (hq : q + 1 = 6 * j)
    (h₂ : ∀ j, j ≠ u → j ≠ v → a j = 2) (h : (m + 1) + (m + 1) = n + 1)
    (hb : Bijective (toAbs (k := ℝ) ((𝓡∂ (n + 1)).boundary (Fibre a)) (m + 1)))
    (μ : PairH ℝ (Fibre a) ((𝓡∂ (n + 1)).boundary (Fibre a)) (n + 1) →ₗ[ℝ] ℝ)
    (hμ : ∀ x, (∀ y, μ (pairCup _ h x y) = 0) → x = 0) :
    pairIndex _ h μ = 8 * j ∨ pairIndex _ h μ = -(8 * j) := by
  have ha (i : ι) : 2 ≤ a i := by
    by_cases h₃ : i = u
    · rw [h₃, hu]
      norm_num
    · by_cases h₄ : i = v
      · rw [h₄, hv]
        omega
      · exact (h₂ i h₃ h₄).ge
  have hsub := subsingleton_absH_top (n := n) hm huv hu h₂
  obtain ⟨hf, hd⟩ := finrank_absH_fibre (n := n) hm huv hu h₂ m
  rw [ite_eq_left rfl, hv] at hd
  let E : PairH ℝ (Fibre a) ((𝓡∂ (n + 1)).boundary (Fibre a)) (m + 1) ≃ₗ[ℝ]
    AbsH ℝ (Fibre a) (m + 1) := LinearEquiv.ofBijective _ hb
  have hf' : FiniteDimensional ℝ (PairH ℝ (Fibre a) ((𝓡∂ (n + 1)).boundary (Fibre a)) (m + 1)) :=
    Module.Finite.equiv E.symm
  -- the class `c`
  have := nontrivial_absH_punct (ι := ι) m.succ_pos hm
  obtain ⟨τ, hτ⟩ := exists_ne (0 : AbsH ℝ (Punct ι) (m + 1))
  set e := absPull (baseMap ha) (m + 1) τ with he
  obtain ⟨c₀, hc₀⟩ := exists_difference (u := u) (v := v) ha (m + 1) τ
  have hBA := boundary_subset_nearSet (n := n) ha
  set c := res (hBA.trans (nearSet_subset ha)) (m + 1) c₀ with hc
  have hc' : toAbs _ (m + 1) c = (rootRep a (m + 1) (turnRoot a) - 1) e := by
    rw [hc, toAbs_res, hc₀, LinearMap.sub_apply, one_apply_eq_self,
      ← absPull_eq_of_homotopy (homotopic_lowMap ha).some]
    congr 1
    refine Eq.trans ?_ (absPull_absPull (rootMap (turnRoot a)) (baseMap ha) (m + 1) τ).symm
    refine LinearMap.congr_fun (congrArg (fun f => absPull f (m + 1)) ?_) τ
    exact ContinuousMap.ext fun x => highMap_eq ha (turnRoot a) (fun _ => rfl) x
  have hbij := bijective_rootRep_turnRoot_sub_one (n := n) hm hmo huv hu hv (by norm_num)
    (by omega) (Nat.odd_iff.2 (by omega)) h₂ m
  let w : ZMod 3 × ZMod q → PairH ℝ (Fibre a) ((𝓡∂ (n + 1)).boundary (Fibre a)) (m + 1) :=
    rootClass huv hu hv c
  have hw₀ : w 0 = c := rootClass_zero c
  -- the translates of `c` generate
  have hspan : Submodule.span ℝ (range w) = ⊤ := by
    have h₃ := span_rootRep_eq_top (n := n) hm huv hu hv h₂ ha (by omega) hτ
    have h₄ := congrArg (Submodule.map (rootRep a (m + 1) (turnRoot a) - 1)) h₃
    rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.2 hbij.2, ← range_comp] at h₄
    have h₅ := congrArg (Submodule.map E.symm.toLinearMap) h₄
    rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range, ← range_comp] at h₅
    rw [← h₅]
    congr 2
    funext g
    refine E.injective (Eq.trans ?_ (E.apply_symm_apply _).symm)
    change toAbs _ (m + 1) (rootClass huv hu hv c g) = _
    have h₆ (T : End ℝ (AbsH ℝ (Fibre a) (m + 1))) (hT : T * rootRep a (m + 1) (turnRoot a) =
        rootRep a (m + 1) (turnRoot a) * T) :
        T ((rootRep a (m + 1) (turnRoot a) - 1) e) =
          (rootRep a (m + 1) (turnRoot a) - 1) (T e) := by
      rw [LinearMap.sub_apply, LinearMap.sub_apply, one_apply_eq_self, one_apply_eq_self, map_sub,
        ← mul_apply_eq_comp, hT, mul_apply_eq_comp]
    rw [toAbs_rootClass, hc']
    exact h₆ _ (by rw [← map_mul, ← map_mul, mul_comm])
  let F : ZMod 3 × ZMod q → ℝ := fun g => μ (pairCup _ h (w 0) (w g))
  have hF (g g') : μ (pairCup _ h (w g) (w g')) = F (g' - g) :=
    congrArg μ (pairCup_rootClass (coprime_left hu hv hq h₂) (coprime_right huv hu hv hq h₂)
      h c g g')
  have hneg (g) : F (-g) = F g := by
    have hBf : MapsTo (rootMap (pairRoot a huv hu hv g)) (nearSet ha) (nearSet ha) := fun x hx => by
      change 3 * (poly a _).re < _
      rwa [val_rootMap, poly_diagMul]
    have h₃ : w g = res hBA (m + 1) (pairPull (rootMap (pairRoot a huv hu hv g)) hBf (m + 1)
        (res (nearSet_subset ha) (m + 1) c₀)) := by
      rw [res_pairPull, ← pairPull_res _ (mapsTo_rootMap _) hBA, res_res]
      rfl
    have h₄ := hF g 0
    rw [zero_sub] at h₄
    rw [← h₄]
    refine congrArg μ ?_
    rw [h₃, hw₀, hc, ← res_res hBA (nearSet_subset ha)]
    exact pairCup_comm_of_res (isOpen_nearSet ha) hBA hmo.add_one h _ _
  have hzero (g : ZMod 3 × ZMod q) (hg : ¬∃ A B : ℤ, (A : ZMod 3) = g.1 ∧ (B : ZMod q) = g.2 ∧
      (-1 ≤ A ∧ A ≤ 1) ∧ (-1 ≤ B ∧ B ≤ 1) ∧ A - B ≤ 1 ∧ B - A ≤ 1) : F g = 0 := by
    have h₃ := pairCup_difference_eq_zero (n := n) huv hu hv ha le_rfl (by omega) g hg h c₀
    refine (congrArg μ ?_).trans (map_zero μ)
    rw [hw₀]
    exact h₃
  have hsum (s : Finset (ZMod 3 × ZMod q)) (hs : ∑ g ∈ s, w g = 0) : ∑ g ∈ s, F g = 0 := by
    change ∑ g ∈ s, (μ ∘ₗ pairCup _ h (w 0)) (w g) = 0
    rw [← map_sum, hs, map_zero]
  have hrep := sum_rootRep_pairRoot (n := n) (huv := huv) (hu := hu) (hv := hv) (by norm_num)
    (by omega) m (toAbs _ (m + 1) c)
  have hcyc : IsCyclicPairing F := by
    refine ⟨hneg, fun β => ?_, fun α => ?_, fun α β h₃ h₄ h₅ => hzero _ ?_, hzero _ ?_⟩
    · have h₃ : ∑ α, w (α, β) = 0 := hb.1 (by
        rw [map_sum, map_zero, ← hrep.1 β]
        exact Finset.sum_congr rfl fun α _ => toAbs_rootClass c _)
      change ∑ α, (μ ∘ₗ pairCup _ h (w 0)) (w (α, β)) = 0
      rw [← map_sum, h₃, map_zero]
    · have h₃ : ∑ β, w (α, β) = 0 := hb.1 (by
        rw [map_sum, map_zero, ← hrep.2 α]
        exact Finset.sum_congr rfl fun β _ => toAbs_rootClass c _)
      change ∑ β, (μ ∘ₗ pairCup _ h (w 0)) (w (α, β)) = 0
      rw [← map_sum, h₃, map_zero]
    · rintro ⟨A, B, -, hB, -, ⟨h₆, h₇⟩, -⟩
      have h₈ : B = 0 ∨ B = 1 ∨ B = -1 := by omega
      rcases h₈ with rfl | rfl | rfl
      · exact h₃ (by simpa using hB.symm)
      · exact h₄ (by simpa using hB.symm)
      · exact h₅ (by simpa using hB.symm)
    · rintro ⟨A, B, hA, hB, ⟨h₃, h₄⟩, ⟨h₅, h₆⟩, h₇, -⟩
      have h₈ : (3 : ℤ) ∣ A - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 (by
        push_cast
        exact sub_eq_zero.2 hA)
      have h₉ : (q : ℤ) ∣ B + 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 (by
        push_cast
        rw [hB]
        exact neg_add_cancel 1)
      have h₁₀ : B + 1 = 0 := by
        by_contra h₁₀
        have := Int.le_of_dvd (by omega) h₉
        omega
      omega
  have hne : F (1, 1) ≠ 0 := fun h₃ => by
    have h₄ := hcyc.eq_zero_of_apply_one_one (by omega) h₃
    have h₅ : c = 0 := by
      refine hμ c fun x => ?_
      have hx : x ∈ Submodule.span ℝ (range w) := hspan ▸ Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, rfl⟩ := hx
        rw [← hw₀, hF, h₄]
        rfl
      | zero => rw [map_zero, map_zero]
      | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
      | smul r x _ hx => rw [map_smul, map_smul, hx, smul_zero]
    rw [h₅, map_zero] at hc'
    have h₆ : e = 0 := hbij.1 (hc'.symm.trans (map_zero _).symm)
    refine hτ ?_
    rw [← absPull_sphereMap_baseMap ha (m + 1) τ, ← he, h₆, map_zero]
  have hrank : finrank ℝ (PairH ℝ (Fibre a) ((𝓡∂ (n + 1)).boundary (Fibre a)) (m + 1)) ≤
      2 * (q - 1) := (E.finrank_eq.trans hd).le
  rcases lt_or_gt_of_ne hne with h₃ | h₃
  · right
    have h₄ : IsCyclicPairing (-F) := ⟨fun g => congrArg Neg.neg (hcyc.map_neg g),
      fun β => (Finset.sum_neg_distrib _).trans (neg_eq_zero.2 (hcyc.sum_left β)),
      fun α => (Finset.sum_neg_distrib _).trans (neg_eq_zero.2 (hcyc.sum_right α)),
      fun α β h₅ h₆ h₇ => neg_eq_zero.2 (hcyc.eq_zero α β h₅ h₆ h₇), neg_eq_zero.2 hcyc.eq_zero'⟩
    have h₅ : pairIndex _ h (-μ) = 8 * j :=
      quadIndex_eq_of_cyclic hq hrank (β := (pairCup _ h).compr₂ (-μ)) (v := w)
        (F := -F)
        (fun g g' => congrArg Neg.neg (hF g g')) h₄ (neg_pos.2 h₃)
    rw [pairIndex_neg] at h₅
    exact neg_eq_iff_eq_neg.1 h₅
  · exact Or.inl (quadIndex_eq_of_cyclic hq hrank (β := (pairCup _ h).compr₂ μ) (v := w)
      hF hcyc h₃)

end Index

end TopComb.BrieskornFibres
