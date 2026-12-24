module

public import TopComb.Cohomology.ReducedPower.LowestPower
public import TopComb.CechBorel.PowerCochains
public import Mathlib.Algebra.Module.ZMod

/-!
# Power operations in equivariant tuple cohomology

Let `p` be a prime. For a pair `(K, L)` of complexes with an action of `G` on the vertices,
`CechBorel.tuplePower K L k m : Hᵏ_G(K, L; ℤ_p) → Hᵐ_G(K, L; ℤ_p)` takes the class of a cocycle `c`
to the class of the cocycle `w ↦ D_m(c(w))`, where `D_m = ReducedPower.power p k m` is the natural
operation on the cocycles of the standard simplices.

* `CechBorel.tuplePower_naturality`: naturality in the group, the complexes and the map.
* `CechBorel.exists_tuplePower_self`: for `m = k` even it is the multiplication by a scalar `≠ 0`,
  which depends on `p` and `k` only.
* `CechBorel.tuplePower_top`: for `m = p k` it is the `p`-th power.
* `CechBorel.tuplePower_eq_zero_of_gt`, `CechBorel.tuplePower_eq_zero_of_lt`,
  `CechBorel.tuplePower_eq_zero_of_not_dvd`: it vanishes for `m > p k`, for `m < k`, and unless
  `p - 1` divides `(p k + 1 - m) / 2`.
* `CechBorel.tuplePower_cup`: the Cartan formula for even degrees.
-/

@[expose] public section

noncomputable section

open CategoryTheory Finset TopComb.Smith TopComb.ReducedPower

namespace TopComb.CechBorel

universe u

section Lift

variable {p : ℕ} {Z H N : Type*} [AddCommGroup Z] [AddCommGroup H] [AddCommGroup N]
  [Module (ZMod p) Z] [Module (ZMod p) H] [Module (ZMod p) N]

/-- **Additive maps on quotients**: an additive map on `Z` that vanishes on the kernel of a
surjection `Z → H` of vector spaces over `ℤ_p` induces a linear map on `H`. -/
theorem exists_linearMap_of_additive (π : Z →ₗ[ZMod p] H) (hπ : Function.Surjective π) (f : Z → N)
    (hadd : ∀ a b, f (a + b) = f a + f b) (h₀ : ∀ a, π a = 0 → f a = 0) :
    ∃ F : H →ₗ[ZMod p] N, ∀ a, F (π a) = f a := by
  have h : ∀ a b, π a = π b → f a = f b := fun a b h => by
    rw [← sub_add_cancel a b, hadd, h₀ (a - b) (by rw [map_sub, h, sub_self]), zero_add]
  refine ⟨AddMonoidHom.toZModLinearMap p <| AddMonoidHom.mk' (fun x => f (Function.surjInv hπ x))
    fun x y => ?_, fun a => h _ _ (Function.surjInv_eq hπ _)⟩
  rw [← hadd]
  exact h _ _ (by
    rw [map_add, Function.surjInv_eq hπ, Function.surjInv_eq hπ, Function.surjInv_eq hπ])

end Lift

variable {p : ℕ} [Fact p.Prime] {W : Type u} {G : Type} [Group G] [MulAction G W]
  {K L L₁ L₂ L₃ : PreAbstractSimplicialComplex W}

/-- The power operations take the cocycle `0` to `0`. -/
theorem power_zero (k m : ℕ) : (power p k m 0 : ZMod p) = 0 :=
  MultilinearMap.map_zero (powerFamily p k m)

/-- **The power operation on cocycles**: `w ↦ D_m(c(w))`. -/
def powerCocycle {k : ℕ} (m : ℕ) (c : cocycles K L (trivialCoeff G (Fp.{u} p)) k) :
    cocycles K L (trivialCoeff G (Fp.{u} p)) m :=
  ⟨evalCochain (cocycleFamily c) (power p k m) fun w hw => by
      rw [cocycleFamily_eq_zero c w hw, power_zero],
    mem_cocycles.2 (Subtype.ext (funext fun w => by
      rw [coboundary_evalCochain, d_power]
      rfl))⟩

theorem powerCocycle_apply {k m : ℕ} (c : cocycles K L (trivialCoeff G (Fp.{u} p)) k)
    (w : Tuple K m) :
    (powerCocycle m c).1.1 w = ULift.up (power p k m ((cocycleFamily c).val m w)) :=
  rfl

/-- `L ⊆ L ∪ L`. -/
theorem cupSpans_self (L : PreAbstractSimplicialComplex W) : CupSpans L L L := fun h => Or.inl h

theorem cocycleClass_powerCocycle_add {k : ℕ} (m : ℕ)
    (c d : cocycles K L (trivialCoeff G (Fp.{u} p)) k) :
    cocycleClass K L _ m (powerCocycle m (c + d)) =
      cocycleClass K L _ m (powerCocycle m c) + cocycleClass K L _ m (powerCocycle m d) := by
  rw [← map_add, ← sub_eq_zero, ← map_sub]
  refine cocycleClass_eq_zero_of_mem_cob_prod (cocycleFamily c) (cocycleFamily d)
    (power_add_mem_cob (p := p) k m) (fun x => ?_) (fun y => ?_) (cupSpans_self L)
    (fun w hw => cocycleFamily_eq_zero c w hw) (fun w hw => cocycleFamily_eq_zero d w hw) _
    fun w => rfl
  · change (power p k m (x + 0) - (power p k m x + power p k m 0) : ZMod p) = 0
    rw [power_zero, add_zero, add_zero, sub_self]
  · change (power p k m (0 + y) - (power p k m 0 + power p k m y) : ZMod p) = 0
    rw [power_zero, zero_add, zero_add, sub_self]

theorem cocycleClass_powerCocycle_eq_zero {k : ℕ} (m : ℕ)
    {c : cocycles K L (trivialCoeff G (Fp.{u} p)) k} (hc : cocycleClass K L _ k c = 0) :
    cocycleClass K L _ m (powerCocycle m c) = 0 := by
  have h₀ : cocycleClass K L _ m
      (powerCocycle m (0 : cocycles K L (trivialCoeff G (Fp.{u} p)) k)) = 0 := by
    have h := cocycleClass_powerCocycle_add m (0 : cocycles K L (trivialCoeff G (Fp.{u} p)) k) 0
    rwa [add_zero, left_eq_add] at h
  cases k with
  | zero =>
    rw [cocycleClass_zero_injective (hc.trans (map_zero _).symm)]
    exact h₀
  | succ k =>
    obtain ⟨b, hb⟩ := (cocycleClass_succ_eq_zero_iff c).1 hc
    refine cocycleClass_eq_zero_of_mem_cob (cochainFamily b)
      (power_coboundary_mem_cob (p := p) k m) ?_ (fun w hw => cochainFamily_eq_zero b w hw) _
      fun w => ?_
    · change (power p (k + 1) m (ReducedPower.coboundary k m 0) : ZMod p) = 0
      rw [map_zero, power_zero]
    · refine congrArg (fun v => ULift.up (power p (k + 1) m v)) (Subtype.ext ?_)
      change (cochainFamily c.1).val m w = cochainD (ZMod p) k m ((cochainFamily b).val m w)
      rw [cochainD_cochainFamily, hb]

variable (K L) in
theorem exists_tuplePower (k m : ℕ) : ∃ F : tupleCohomology K L (trivialCoeff G (Fp.{u} p)) k
    →ₗ[ZMod p] tupleCohomology K L (trivialCoeff G (Fp.{u} p)) m, ∀ c,
      F (cocycleClass K L _ k c) = cocycleClass K L _ m (powerCocycle m c) :=
  exists_linearMap_of_additive (Z := cocycles K L (trivialCoeff G (Fp.{u} p)) k)
    (H := tupleCohomology K L (trivialCoeff G (Fp.{u} p)) k)
    (N := tupleCohomology K L (trivialCoeff G (Fp.{u} p)) m) (cocycleClass K L _ k)
    (cocycleClass_surjective (K := K) (L := L) (ρ := trivialCoeff G (Fp.{u} p)) (n := k)) _
    (cocycleClass_powerCocycle_add m) fun _ => cocycleClass_powerCocycle_eq_zero m

variable (K L) in
/-- **The power operation** `Hᵏ_G(K, L; ℤ_p) → Hᵐ_G(K, L; ℤ_p)` in equivariant tuple
cohomology. -/
def tuplePower (k m : ℕ) : tupleCohomology K L (trivialCoeff G (Fp.{u} p)) k ⟶
    tupleCohomology K L (trivialCoeff G (Fp.{u} p)) m :=
  ModuleCat.ofHom (exists_tuplePower K L k m).choose

/-- The power operation on the class of a cocycle. -/
theorem tuplePower_cocycleClass (k m : ℕ) (c : cocycles K L (trivialCoeff G (Fp.{u} p)) k) :
    (tuplePower K L k m).hom (cocycleClass K L _ k c) = cocycleClass K L _ m (powerCocycle m c) :=
  (exists_tuplePower K L k m).choose_spec c

/-- Operations that are coboundaries of natural functions vanish in cohomology. -/
theorem tuplePower_eq_zero_of_mem_cob {k m : ℕ} (h : power p k m ∈ (Functions p k).cob m) :
    tuplePower (p := p) (G := G) K L k m = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨c, rfl⟩ := exists_cocycleClass x
  rw [tuplePower_cocycleClass]
  exact cocycleClass_eq_zero_of_mem_cob (cocycleFamily c) h (power_zero k m)
    (fun w hw => cocycleFamily_eq_zero c w hw) _ fun w => rfl

/-- **Vanishing below the degree**: the operation to a degree `m < k` is zero. -/
theorem tuplePower_eq_zero_of_lt {k m : ℕ} (h : m < k) :
    tuplePower (p := p) (G := G) K L k m = 0 :=
  tuplePower_eq_zero_of_mem_cob (power_mem_cob_of_lt h)

/-- **Vanishing above the `p`-th power**: the operation to a degree `m > p k` is zero. -/
theorem tuplePower_eq_zero_of_gt {k m : ℕ} (h : p * k < m) :
    tuplePower (p := p) (G := G) K L k m = 0 :=
  tuplePower_eq_zero_of_mem_cob (by rw [power_above h]; exact Submodule.zero_mem _)

/-- **Vanishing** unless `p - 1` divides `(p k + 1 - m) / 2`. -/
theorem tuplePower_eq_zero_of_not_dvd {k m : ℕ} (h : ¬ p - 1 ∣ (p * k + 1 - m) / 2) :
    tuplePower (p := p) (G := G) K L k m = 0 :=
  tuplePower_eq_zero_of_mem_cob (power_mem_cob_of_not_dvd h)

/-- **The power operation from degree `k` to degree `k`**, `k` even, is the multiplication by a
nonzero scalar, which depends on `p` and `k` only. -/
theorem exists_tuplePower_self (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : Even k) :
    ∃ s : ZMod p, s ≠ 0 ∧ ∀ {W : Type u} {G : Type} [Group G] [MulAction G W]
      {K L : PreAbstractSimplicialComplex W}
      (x : tupleCohomology K L (trivialCoeff G (Fp.{u} p)) k),
      (tuplePower K L k k).hom x = s • x := by
  obtain ⟨s, hs, h⟩ := exists_power_self (p := p) hk
  refine ⟨s, hs, fun {W G _ _ K L} x => ?_⟩
  obtain ⟨c, rfl⟩ := exists_cocycleClass x
  rw [tuplePower_cocycleClass, ← map_smul, ← sub_eq_zero, ← map_sub]
  refine cocycleClass_eq_zero_of_mem_cob (cocycleFamily c) h ?_
    (fun w hw => cocycleFamily_eq_zero c w hw) _ fun w => rfl
  change (power p k k 0 - s • (0 : ZMod p) : ZMod p) = 0
  rw [power_zero, smul_zero, sub_zero]

/-! ### Naturality -/

section Naturality

variable {W₁ W₂ : Type u} {G₁ G₂ : Type} [Group G₁] [Group G₂] [MulAction G₁ W₁]
  [MulAction G₂ W₂] {K₁ L₁ : PreAbstractSimplicialComplex W₁}
  {K₂ L₂ : PreAbstractSimplicialComplex W₂}

/-- **Naturality of the power operations** along a map of the vertices equivariant along
`α : G₁ → G₂`. -/
theorem tuplePower_naturality (α : G₁ →* G₂) (f : W₁ → W₂)
    (hf : ∀ g w, f (g • w) = α g • f w) (hK : Carries f K₁ K₂) (hL : Carries f L₁ L₂)
    (hφ : ∀ g m, LinearMap.id (R := ZMod p) (trivialCoeff G₂ (Fp.{u} p) (α g) m) =
      trivialCoeff G₁ (Fp.{u} p) g (LinearMap.id (R := ZMod p) m)) (k m : ℕ) :
    tuplePower K₂ L₂ k m ≫ tupleCohomologyMap α f hf hK hL LinearMap.id hφ m =
      tupleCohomologyMap α f hf hK hL LinearMap.id hφ k ≫ tuplePower K₁ L₁ k m := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨c, rfl⟩ := exists_cocycleClass x
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    tuplePower_cocycleClass, tupleCohomologyMap_cocycleClass, tupleCohomologyMap_cocycleClass,
    tuplePower_cocycleClass]
  rfl

end Naturality

/-! ### The `p`-th power -/

/-- The initial segment as a cell. -/
theorem frontPos_eq_seg {a b n : ℕ} (h : a + b = n) : frontPos h = seg a 0 n :=
  funext fun i => Fin.ext (by rw [seg_val]; change i.1 = _; omega)

/-- The final segment as a cell. -/
theorem backPos_eq_seg {a b n : ℕ} (h : a + b = n) : backPos h = seg b a n :=
  funext fun i => Fin.ext (by rw [seg_val]; change a + i.1 = _; omega)

/-- **The `N`-fold product of a cocycle with itself**, `N ≥ 1`. -/
def cupPowerCocycle {k : ℕ} (N : ℕ) (hN : N ≠ 0) (c : cocycles K L (trivialCoeff G (Fp.{u} p)) k) :
    cocycles K L (trivialCoeff G (Fp.{u} p)) (N * k) :=
  ⟨evalCochain (cocycleFamily c) (fun v => cupPower k N (fun _ => v.1) OrderHom.id) fun w hw => by
      rw [cocycleFamily_eq_zero c w hw]
      exact prod_eq_zero (mem_range.2 (Nat.pos_of_ne_zero hN)) rfl,
    mem_cocycles.2 (Subtype.ext (funext fun w => by
      rw [coboundary_evalCochain]
      refine congrArg ULift.up ?_
      rw [functions_d_apply]
      exact congrFun (cochainD_cupPower (F := ZMod p) k N
        (x := fun _ => ((cocycleFamily c).val (N * k + 1) w).1) fun _ =>
          LinearMap.mem_ker.1 ((cocycleFamily c).val (N * k + 1) w).2) OrderHom.id))⟩

theorem cupPowerCocycle_apply {k N : ℕ} (hN : N ≠ 0)
    (c : cocycles K L (trivialCoeff G (Fp.{u} p)) k) (w : Tuple K (N * k)) :
    (cupPowerCocycle N hN c).1.1 w =
      ULift.up (cupPower k N (fun _ => ((cocycleFamily c).val (N * k) w).1) OrderHom.id) :=
  rfl

/-- The `(N + 1)`-fold product is the product of the `N`-fold product and the cocycle. -/
theorem cupPowerCocycle_succ {k N : ℕ} (hN : N ≠ 0)
    (c : cocycles K L (trivialCoeff G (Fp.{u} p)) k) :
    cupPowerCocycle (N + 1) N.succ_ne_zero c =
      cupCocycle (scalarPairing (trivialCoeff G (Fp.{u} p))) (cupSpans_self L)
        (Nat.succ_mul N k).symm (cupPowerCocycle N hN c) c := by
  refine Subtype.ext (Subtype.ext (funext fun w => ?_))
  rw [cupPowerCocycle_apply, cupPower_succ, cup_apply]
  refine congrArg ULift.up (congrArg₂ (· * ·) ?_ ?_)
  · change cupPower k N (fun _ => ((cocycleFamily c).val _ w).1) _ =
      cupPower k N (fun _ => ((cocycleFamily c).val _ (w.comp (frontPos _))).1) OrderHom.id
    rw [frontPos_eq_seg]
    rfl
  · change _ = (c.1.1 (w.comp (backPos _))).down
    rw [backPos_eq_seg]
    rfl

/-- The value of the one-fold product. -/
theorem cupPowerCocycle_one_apply {k : ℕ} (c : cocycles K L (trivialCoeff G (Fp.{u} p)) k)
    (w : Tuple K (1 * k)) :
    (cupPowerCocycle 1 one_ne_zero c).1.1 w = c.1.1 (w.comp (seg k 0 (1 * k))) := by
  rw [cupPowerCocycle_apply, cupPower, prod_range_one, Nat.zero_mul]
  rfl

/-- **The top power operation** is the `p`-th power. -/
theorem tuplePower_top {k : ℕ} (hk : Even k) (c : cocycles K L (trivialCoeff G (Fp.{u} p)) k) :
    (tuplePower K L k (p * k)).hom (cocycleClass K L _ k c) =
      cocycleClass K L _ (p * k) (cupPowerCocycle p (Fact.out : p.Prime).ne_zero c) := by
  rw [tuplePower_cocycleClass]
  exact congrArg _ (Subtype.ext (Subtype.ext (funext fun w => congrArg ULift.up (power_top hk _))))

/-! ### The Cartan formula -/

/-- The family of a product of cocycles. -/
theorem cocycleFamily_cupCocycle (hL : CupSpans L₁ L₂ L₃) {k l n : ℕ} (h : k + l = n)
    (c : cocycles K L₁ (trivialCoeff G (Fp.{u} p)) k)
    (d : cocycles K L₂ (trivialCoeff G (Fp.{u} p)) l) {m : ℕ} (w : Tuple K m) :
    (cocycleFamily (cupCocycle (scalarPairing (trivialCoeff G (Fp.{u} p))) hL h c d)).val m w =
      cupCocycles h ((cocycleFamily c).val m w) ((cocycleFamily d).val m w) := by
  refine Subtype.ext (funext fun μ => ?_)
  rw [cupCocycles_val, cup_apply]
  change (c.1.1 ((w.comp μ).comp (frontPos h))).down *
    (d.1.1 ((w.comp μ).comp (backPos h))).down = _
  rw [frontPos_eq_seg, backPos_eq_seg]
  rfl

/-- The values of the product of the power operations of two cocycles. -/
theorem cupCocycle_powerCocycle_apply (hL : CupSpans L₁ L₂ L₃) {k l a b m : ℕ} (h : a + b = m)
    (c : cocycles K L₁ (trivialCoeff G (Fp.{u} p)) k)
    (d : cocycles K L₂ (trivialCoeff G (Fp.{u} p)) l) (w : Tuple K m) :
    (cupCocycle (scalarPairing (trivialCoeff G (Fp.{u} p))) hL h (powerCocycle a c)
      (powerCocycle b d)).1.1 w = ULift.up
        ((power p k a ((ReducedPower.cocycles (ZMod p) k).map (seg a 0 m)
          ((cocycleFamily c).val m w)) : ZMod p) *
          (power p l b ((ReducedPower.cocycles (ZMod p) l).map (seg b a m)
            ((cocycleFamily d).val m w)) : ZMod p)) := by
  refine congrArg ULift.up (congrArg₂ (· * ·) ?_ ?_)
  · change (power p k a ((cocycleFamily c).val a (w.comp (frontPos h))) : ZMod p) = _
    rw [frontPos_eq_seg, TupleFamily.comp]
  · change (power p l b ((cocycleFamily d).val b (w.comp (backPos h))) : ZMod p) = _
    rw [backPos_eq_seg, TupleFamily.comp]

/-- Sums in the coefficient group `ℤ_p`. -/
theorem sum_up {ι : Type*} (s : Finset ι) (f : ι → ZMod p) :
    ∑ i ∈ s, (ULift.up (f i) : Fp.{u} p) = ULift.up (∑ i ∈ s, f i) :=
  (map_sum (ULift.moduleEquiv (R := ZMod p) (M := ZMod p)).symm f s).symm

/-- **The Cartan formula with all terms**, for cocycles of even degree. -/
theorem cocycleClass_powerCocycle_cup (hp : p ≠ 2) (hL : CupSpans L₁ L₂ L₃) {k l n : ℕ}
    (h : k + l = n) (hk : Even k) (hl : Even l) (m : ℕ)
    (c : cocycles K L₁ (trivialCoeff G (Fp.{u} p)) k)
    (d : cocycles K L₂ (trivialCoeff G (Fp.{u} p)) l) :
    cocycleClass K L₃ _ m (powerCocycle m
      (cupCocycle (scalarPairing (trivialCoeff G (Fp.{u} p))) hL h c d)) =
        ∑ q ∈ ((antidiagonal m).filter fun q => Even q.1 ∨ Even q.2).attach,
          cocycleClass K L₃ _ m (cupCocycle (scalarPairing (trivialCoeff G (Fp.{u} p))) hL
            (mem_antidiagonal.1 (mem_filter.1 q.2).1) (powerCocycle q.1.1 c)
              (powerCocycle q.1.2 d)) := by
  rw [← map_sum, ← sub_eq_zero, ← map_sub]
  refine cocycleClass_eq_zero_of_mem_cob_prod (cocycleFamily c) (cocycleFamily d)
    (power_cup_mem_cob h hp hk hl m) (fun x => ?_) (fun y => ?_) hL
    (fun w hw => cocycleFamily_eq_zero c w hw) (fun w hw => cocycleFamily_eq_zero d w hw) _
    fun w => ?_
  · change (power p n m (cupCocycles h x 0) - powerProduct p k l m (x, 0) : ZMod p) = 0
    rw [map_zero, power_zero, zero_sub, neg_eq_zero]
    refine sum_eq_zero fun q _ => ?_
    dsimp only
    rw [map_zero, power_zero, mul_zero]
  · change (power p n m (cupCocycles h 0 y) - powerProduct p k l m (0, y) : ZMod p) = 0
    rw [map_zero, LinearMap.zero_apply, power_zero, zero_sub, neg_eq_zero]
    refine sum_eq_zero fun q _ => ?_
    dsimp only
    rw [map_zero, power_zero, zero_mul]
  · change (powerCocycle m
      (cupCocycle (scalarPairing (trivialCoeff G (Fp.{u} p))) hL h c d)).1.1 w -
      _ = _
    rw [powerCocycle_apply, cocycleFamily_cupCocycle]
    refine congrArg₂ (fun a b : ULift (ZMod p) => a - b) rfl ?_
    rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    rw [sum_congr rfl fun q _ => cupCocycle_powerCocycle_apply hL _ c d w]
    refine (sum_up (p := p) _ _).trans (congrArg ULift.up ?_)
    exact sum_attach (M := ZMod p) ((antidiagonal m).filter fun q => Even q.1 ∨ Even q.2)
      fun q => ((power p k q.1 ((ReducedPower.cocycles (ZMod p) k).map (seg q.1 0 m)
        ((cocycleFamily c).val m w)) : ZMod p) *
          (power p l q.2 ((ReducedPower.cocycles (ZMod p) l).map (seg q.2 q.1 m)
            ((cocycleFamily d).val m w)) : ZMod p) : ZMod p)

/-- **The degrees of the nonzero operations**: if the operation from an even degree `k` to an even
degree `a` is not zero, then `a = k + 2 i (p - 1)` for some `i`. -/
theorem exists_degree_of_tuplePower_ne_zero {k a : ℕ} (hk : Even k) (ha : Even a)
    (h : tuplePower (p := p) (G := G) K L k a ≠ 0) : ∃ i, a = k + 2 * i * (p - 1) := by
  have h₁ : k ≤ a := not_lt.1 fun h' => h (tuplePower_eq_zero_of_lt h')
  have h₂ : a ≤ p * k := not_lt.1 fun h' => h (tuplePower_eq_zero_of_gt h')
  have h₃ : p - 1 ∣ (p * k + 1 - a) / 2 := by_contra fun h' => h (tuplePower_eq_zero_of_not_dvd h')
  obtain ⟨k, rfl⟩ := hk
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨P, hP⟩ : ∃ P, p = P + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
  obtain ⟨t, ht⟩ := h₃
  have hP' : p - 1 = P := by omega
  rw [hP'] at ht ⊢
  rw [hP] at ht h₂
  have e : (P + 1) * (k + k) = 2 * (P * k) + 2 * k := by ring
  rw [e] at ht h₂
  have h₄ : P * k + k = a + P * t := by omega
  have h₅ : P * t ≤ P * k := by omega
  rcases Nat.eq_zero_or_pos P with rfl | hP₀
  · exact ⟨0, by omega⟩
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_mul_le_mul_left h₅ hP₀)
    refine ⟨r, ?_⟩
    have e₁ : P * (t + r) = P * t + P * r := by ring
    have e₂ : 2 * r * P = 2 * (P * r) := by ring
    omega

/-- **The Cartan formula** for classes of even degrees `k` and `l`, `p` odd: the operation of the
degree `2 s (p - 1)` on the product is the sum of the products of the operations of the degrees
`2 i (p - 1)` and `2 (s - i) (p - 1)`. -/
theorem tuplePower_cup (hp : p ≠ 2) (hL : CupSpans L₁ L₂ L₃) {k l n s m : ℕ} (h : k + l = n)
    (hm : n + 2 * s * (p - 1) = m) (hk : Even k) (hl : Even l)
    (hd : ∀ i : Fin (s + 1), (k + 2 * i * (p - 1)) + (l + 2 * (s - i) * (p - 1)) = m)
    (x : tupleCohomology K L₁ (trivialCoeff G (Fp.{u} p)) k)
    (y : tupleCohomology K L₂ (trivialCoeff G (Fp.{u} p)) l) :
    (tuplePower K L₃ n m).hom
        (tupleCohomologyCup (scalarPairing (trivialCoeff G (Fp.{u} p))) hL h x y) =
      ∑ i : Fin (s + 1), tupleCohomologyCup (scalarPairing (trivialCoeff G (Fp.{u} p))) hL (hd i)
        ((tuplePower K L₁ k (k + 2 * i * (p - 1))).hom x)
        ((tuplePower K L₂ l (l + 2 * (s - i) * (p - 1))).hom y) := by
  let F : ℕ × ℕ → tupleCohomology K L₃ (trivialCoeff G (Fp.{u} p)) m := fun q =>
    if h : q.1 + q.2 = m then tupleCohomologyCup (scalarPairing (trivialCoeff G (Fp.{u} p))) hL h
      ((tuplePower K L₁ k q.1).hom x) ((tuplePower K L₂ l q.2).hom y) else 0
  have hF : ∀ (q : ℕ × ℕ) (h : q.1 + q.2 = m), F q = tupleCohomologyCup
      (scalarPairing (trivialCoeff G (Fp.{u} p))) hL h ((tuplePower K L₁ k q.1).hom x)
        ((tuplePower K L₂ l q.2).hom y) := fun q h => dite_eq_left h
  have h₁ : (tuplePower K L₃ n m).hom
      (tupleCohomologyCup (scalarPairing (trivialCoeff G (Fp.{u} p))) hL h x y) =
        ∑ q ∈ (antidiagonal m).filter fun q => Even q.1 ∨ Even q.2, F q := by
    obtain ⟨c, rfl⟩ := exists_cocycleClass x
    obtain ⟨d, rfl⟩ := exists_cocycleClass y
    rw [tupleCohomologyCup_cocycleClass, tuplePower_cocycleClass,
      cocycleClass_powerCocycle_cup hp hL h hk hl,
      ← sum_attach ((antidiagonal m).filter fun q => Even q.1 ∨ Even q.2) F]
    refine sum_congr (M := tupleCohomology K L₃ (trivialCoeff G (Fp.{u} p)) m) rfl fun q _ => ?_
    rw [hF q.1 (mem_antidiagonal.1 (mem_filter.1 q.2).1), tuplePower_cocycleClass,
      tuplePower_cocycleClass, tupleCohomologyCup_cocycleClass]
  have hmE : Even m := by
    rw [← hm, ← h, mul_assoc]
    exact (hk.add hl).add (even_two_mul _)
  have hP : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  rw [h₁]
  refine Eq.trans ?_ (sum_congr (M := tupleCohomology K L₃ (trivialCoeff G (Fp.{u} p)) m) rfl
    fun (i : Fin (s + 1)) _ => hF (k + 2 * i * (p - 1), l + 2 * (s - i) * (p - 1)) (hd i))
  rw [Fin.sum_univ_eq_sum_range (fun i => F (k + 2 * i * (p - 1), l + 2 * (s - i) * (p - 1)))]
  refine (sum_of_injOn (M := tupleCohomology K L₃ (trivialCoeff G (Fp.{u} p)) m)
    (fun i => (k + 2 * i * (p - 1), l + 2 * (s - i) * (p - 1))) (fun i _ j _ e => ?_)
    (fun i hi => ?_) (fun q hq hq' => ?_) fun i _ => rfl).symm
  · have e₁ : 2 * i * (p - 1) = 2 * j * (p - 1) := Nat.add_left_cancel (Prod.ext_iff.1 e).1
    have e₂ := Nat.eq_of_mul_eq_mul_right hP e₁
    omega
  · rw [mem_coe, mem_filter, mem_antidiagonal]
    refine ⟨hd ⟨i, mem_range.1 hi⟩, Or.inl ?_⟩
    dsimp only
    rw [mul_assoc]
    exact hk.add (even_two_mul _)
  · rw [mem_filter, mem_antidiagonal] at hq
    rw [hF q hq.1]
    have hE : Even q.1 ∧ Even q.2 := by
      have := hq.1 ▸ hmE
      rw [Nat.even_add] at this
      tauto
    by_contra h₀
    have h₂ : tuplePower (p := p) (G := G) K L₁ k q.1 ≠ 0 := fun e => h₀ (by
      rw [e, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply])
    have h₃ : tuplePower (p := p) (G := G) K L₂ l q.2 ≠ 0 := fun e => h₀ (by
      rw [e, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero])
    obtain ⟨i, hi⟩ := exists_degree_of_tuplePower_ne_zero hk hE.1 h₂
    obtain ⟨j, hj⟩ := exists_degree_of_tuplePower_ne_zero hl hE.2 h₃
    have hs : i + j = s := by
      have e₁ : (2 * (i + j)) * (p - 1) = (2 * s) * (p - 1) := by
        have : 2 * (i + j) * (p - 1) = 2 * i * (p - 1) + 2 * j * (p - 1) := by ring
        omega
      have e₂ := Nat.eq_of_mul_eq_mul_right hP e₁
      omega
    refine hq' ⟨i, mem_coe.2 (mem_range.2 (by omega)), Prod.ext hi.symm ?_⟩
    dsimp only
    rw [hj, ← hs, Nat.add_sub_cancel_left]

end TopComb.CechBorel
