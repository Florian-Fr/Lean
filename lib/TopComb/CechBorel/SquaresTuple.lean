module

public import TopComb.CechBorel.SquaresCochains
public import TopComb.CechBorel.ConnectingLinear
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

/-!
# Steenrod squares in equivariant tuple cohomology

For a pair `(K, L)` of complexes with an action of `G` on the vertices,
`CechBorel.tupleSq K L i n m h : Hⁿ_G(K, L; ℤ₂) ⟶ Hᵐ_G(K, L; ℤ₂)`, `i + n = m`, is the Steenrod
square `Sqⁱ`: the class of a cocycle `c` goes to the class of `c ∪ₙ₋ᵢ c` for `i ≤ n`, and to `0`
for `i > n`.

* `CechBorel.tupleSq_famClass`: the value on the class of a cocycle.
* `CechBorel.tupleSq_eq_zero`, `CechBorel.tupleSq_zero`, `CechBorel.tupleSq_self`: `Sqⁱ x = 0` for
  `i > n`, `Sq⁰ x = x`, `Sqⁿ x = x ∪ x`.
* `CechBorel.tupleSq_naturality`: naturality in the group, the complexes and the map.
* `CechBorel.tupleSq_connecting`: `Sqⁱ` commutes with the connecting map of a triple.
* `CechBorel.tupleSq_cup`: the Cartan formula.
-/

noncomputable section

open CategoryTheory Finset TopComb.Smith Simplicial Opposite

namespace TopComb.CechBorel

universe u

section Lift

variable {Z H N : Type*} [AddCommGroup Z] [AddCommGroup H] [AddCommGroup N] [Module (ZMod 2) Z]
  [Module (ZMod 2) H] [Module (ZMod 2) N]

omit [Module (ZMod 2) N] in
theorem eq_of_lift_eq {π : Z →ₗ[ZMod 2] H} {f : Z → N} (hadd : ∀ a b, f (a + b) = f a + f b)
    (h₀ : ∀ a, π a = 0 → f a = 0) {a b : Z} (h : π a = π b) : f a = f b := by
  rw [← sub_add_cancel a b, hadd, h₀ (a - b) (by rw [map_sub, h, sub_self]), zero_add]

/-- **Additive maps on quotients**: an additive map on `Z` that vanishes on the kernel of a
surjection `Z → H` of vector spaces over `ℤ₂` induces a linear map on `H`. -/
def liftAdditive (π : Z →ₗ[ZMod 2] H) (hπ : Function.Surjective π) (f : Z → N)
    (hadd : ∀ a b, f (a + b) = f a + f b) (h₀ : ∀ a, π a = 0 → f a = 0) : H →ₗ[ZMod 2] N :=
  AddMonoidHom.toZModLinearMap 2 <| AddMonoidHom.mk' (fun x => f (Function.surjInv hπ x))
    fun x y => by
      rw [← hadd]
      exact eq_of_lift_eq hadd h₀ (by
        rw [map_add, Function.surjInv_eq hπ, Function.surjInv_eq hπ, Function.surjInv_eq hπ])

theorem liftAdditive_apply (π : Z →ₗ[ZMod 2] H) (hπ : Function.Surjective π) (f : Z → N)
    (hadd : ∀ a b, f (a + b) = f a + f b) (h₀ : ∀ a, π a = 0 → f a = 0) (a : Z) :
    liftAdditive π hπ f hadd h₀ (π a) = f a :=
  eq_of_lift_eq hadd h₀ (Function.surjInv_eq hπ _)

end Lift

section Square

variable {W : Type u} {G : Type} [Group G] [MulAction G W]
  {K L L₁ L₂ L₃ : PreAbstractSimplicialComplex W}

/-- The relation of the normalized higher diagonals. -/
theorem ndiag_rel : ∀ i n, Steenrod.D n (Steenrod.ndiag i n) =
    Steenrod.prevSym Steenrod.ndiag i n + Steenrod.prevFace Steenrod.ndiag i n :=
  Steenrod.isHigherDiagonals_ndiag.rel

/-- **The cocycle `a ∪ⱼ a`** of an invariant cocycle. -/
def famSelf (j : ℕ) (a : invariantCocycles G K L) : invariantCocycles G K L :=
  ⟨Steenrod.cupWith Steenrod.ndiag j a.1 a.1, cupWith_mem _ j cupSpans_left a.2.1 a.2.1,
    Steenrod.cobd_cupWith_self _ ndiag_rel j a.1 a.2.2⟩

/-- The class of `c ∪ₙ₋ᵢ c` for `i ≤ n`, and `0` for `i > n`. -/
def sqClass (i m : ℕ) {n : ℕ} (c : cocycles K L (twoCoeff.{u} G) n) :
    tupleCohomology K L (twoCoeff.{u} G) m :=
  if i ≤ n then famClass m (famSelf (n - i) (famCocycle c)) else 0

theorem famClass_famSelf_add (m j : ℕ) (a b : invariantCocycles G K L) :
    famClass.{u} m (famSelf j (a + b)) = famClass m (famSelf j a) + famClass m (famSelf j b) := by
  rw [← map_add]
  refine famClass_eq_of_add (cupWith_mem Steenrod.ndiag (j + 1) cupSpans_left a.2.1 b.2.1) ?_
  change Steenrod.cupWith _ _ (a.1 + b.1) (a.1 + b.1) + (Steenrod.cupWith _ _ a.1 a.1 +
    Steenrod.cupWith _ _ b.1 b.1) = _
  rw [Steenrod.cupWith_add_self ndiag_rel j a.2.2 b.2.2, add_comm, Steenrod.cancel_mod_two]

theorem famClass_famSelf_cobd (m j : ℕ) {a : invariantCocycles G K L}
    {v : Steenrod.Cochains (tupleSet K)} (hv : v ∈ invariantCochains G K L)
    (h : a.1 = Steenrod.cobd v) : famClass.{u} m (famSelf j a) = 0 := by
  refine famClass_cobd (b := Steenrod.cupWith Steenrod.ndiag j v (Steenrod.cobd v) +
    Steenrod.prevCupWith Steenrod.ndiag j v)
    (Submodule.add_mem _ (cupWith_mem _ j cupSpans_left hv (cobd_mem hv)) ?_) ?_
  · cases j with
    | zero => exact Submodule.zero_mem _
    | succ j => exact cupWith_mem _ j cupSpans_left hv hv
  · change Steenrod.cupWith _ _ a.1 a.1 = _
    rw [h, Steenrod.cupWith_cobd_self ndiag_rel]

theorem famCocycle_add {n : ℕ} (c d : cocycles K L (twoCoeff.{u} G) n) :
    famCocycle (c + d) = famCocycle c + famCocycle d :=
  Subtype.ext (fam_add c.1 d.1)

theorem sqClass_add (i m : ℕ) {n : ℕ} (c d : cocycles K L (twoCoeff.{u} G) n) :
    sqClass i m (c + d) = sqClass i m c + sqClass i m d := by
  rw [sqClass, sqClass, sqClass]
  split_ifs
  · rw [famCocycle_add, famClass_famSelf_add]
  · rw [add_zero]

theorem exists_fam_eq_cobd {n : ℕ} {c : cocycles K L (twoCoeff.{u} G) n}
    (h : cocycleClass K L (twoCoeff.{u} G) n c = 0) :
    ∃ v ∈ invariantCochains G K L, (famCocycle c).1 = Steenrod.cobd v := by
  cases n with
  | zero =>
    have hc : c = 0 := cocycleClass_zero_injective (h.trans (map_zero _).symm)
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [hc, map_zero]
    exact fam_zero
  | succ n =>
    obtain ⟨b, hb⟩ := (cocycleClass_succ_eq_zero_iff c).1 h
    refine ⟨fam b, fam_mem b, ?_⟩
    rw [cobd_fam, hb]
    rfl

theorem sqClass_eq_zero (i m : ℕ) {n : ℕ} {c : cocycles K L (twoCoeff.{u} G) n}
    (h : cocycleClass K L (twoCoeff.{u} G) n c = 0) : sqClass i m c = 0 := by
  obtain ⟨v, hv, e⟩ := exists_fam_eq_cobd h
  rw [sqClass]
  split_ifs
  · exact famClass_famSelf_cobd m _ hv e
  · rfl

variable (K L) in
/-- `Sqⁱ` as a linear map. -/
def tupleSqLinear (i n m : ℕ) :
    tupleCohomology K L (twoCoeff.{u} G) n →ₗ[ZMod 2] tupleCohomology K L (twoCoeff.{u} G) m :=
  liftAdditive (Z := cocycles K L (twoCoeff.{u} G) n)
    (H := tupleCohomology K L (twoCoeff.{u} G) n) (N := tupleCohomology K L (twoCoeff.{u} G) m)
    (cocycleClass K L (twoCoeff.{u} G) n)
    (cocycleClass_surjective (K := K) (L := L) (ρ := twoCoeff.{u} G) (n := n))
    (sqClass i m) (sqClass_add i m) fun _ h => sqClass_eq_zero i m h

theorem tupleSqLinear_cocycleClass (i m : ℕ) {n : ℕ} (c : cocycles K L (twoCoeff.{u} G) n) :
    tupleSqLinear K L i n m (cocycleClass K L (twoCoeff.{u} G) n c) = sqClass i m c := by
  unfold tupleSqLinear
  exact liftAdditive_apply _ _ _ _ _ c

variable (K L) in
/-- **The Steenrod square** `Sqⁱ : Hⁿ_G(K, L; ℤ₂) ⟶ Hᵐ_G(K, L; ℤ₂)`, `m = i + n`, in the
equivariant tuple cohomology of a pair. -/
def tupleSq (i n m : ℕ) (_h : i + n = m) :
    tupleCohomology K L (twoCoeff.{u} G) n ⟶ tupleCohomology K L (twoCoeff.{u} G) m :=
  ModuleCat.homEquiv.symm (tupleSqLinear K L i n m)

theorem hom_tupleSq (i n m : ℕ) (h : i + n = m) :
    (tupleSq (G := G) K L i n m h).hom = tupleSqLinear K L i n m :=
  (ModuleCat.homEquiv (M := tupleCohomology K L (twoCoeff.{u} G) n)
    (N := tupleCohomology K L (twoCoeff.{u} G) m)).apply_symm_apply _

theorem tupleSq_cocycleClass (i n m : ℕ) (h : i + n = m) (c : cocycles K L (twoCoeff.{u} G) n) :
    (tupleSq K L i n m h).hom (cocycleClass K L (twoCoeff.{u} G) n c) = sqClass i m c := by
  rw [hom_tupleSq]
  exact tupleSqLinear_cocycleClass i m c

/-- An invariant cocycle concentrated in degree `n` is the family of its component. -/
theorem famCocycle_cocycleComponent {n : ℕ} {a : invariantCocycles G K L}
    (ha : ∀ m ≠ n, a.1 m = 0) : famCocycle (cocycleComponent.{u} n a) = a :=
  Subtype.ext (eq_fam ⟨a.1, a.2.1⟩ ha)

/-- **The square of the class of a cocycle** of degree `n`: `Sqⁱ[a] = [a ∪ₙ₋ᵢ a]` for `i ≤ n`. -/
theorem tupleSq_famClass {i n m : ℕ} (h : i + n = m) (hi : i ≤ n) {a : invariantCocycles G K L}
    (ha : ∀ m ≠ n, a.1 m = 0) :
    (tupleSq K L i n m h).hom (famClass n a) = famClass m (famSelf (n - i) a) := by
  refine (tupleSq_cocycleClass i n m h (cocycleComponent n a)).trans ?_
  rw [sqClass, ite_eq_left hi, famCocycle_cocycleComponent ha]

/-- **`Sqⁱ x = 0` for `i` greater than the degree of `x`.** -/
theorem tupleSq_eq_zero {i n m : ℕ} (h : i + n = m) (hi : n < i) :
    tupleSq (G := G) K L i n m h = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨c, rfl⟩ := exists_cocycleClass x
  rw [tupleSq_cocycleClass, sqClass, ite_eq_right (not_le.2 hi)]
  rfl

theorem famCocycle_degree {n : ℕ} (c : cocycles K L (twoCoeff.{u} G) n) :
    ∀ m ≠ n, (famCocycle c).1 m = 0 :=
  fam_ne c.1

theorem exists_famClass {n : ℕ} (x : tupleCohomology K L (twoCoeff.{u} G) n) :
    ∃ a : invariantCocycles G K L, (∀ m ≠ n, a.1 m = 0) ∧ famClass n a = x := by
  obtain ⟨c, rfl⟩ := exists_cocycleClass x
  exact ⟨famCocycle c, famCocycle_degree c, famClass_famCocycle c⟩

/-- **`Sq⁰` is the identity.** -/
theorem tupleSq_zero (n : ℕ) : tupleSq (G := G) K L 0 n n (zero_add n) = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨a, ha, rfl⟩ := exists_famClass x
  rw [tupleSq_famClass (zero_add n) (Nat.zero_le n) ha]
  exact famClass_congr (congrFun (Steenrod.cupWith_ndiag_self ha) n)

/-- **`Sqⁿ x = x ∪ x`** for a class `x` of degree `n`, for any product into `(K, L₃)`. -/
theorem tupleSq_self {n m : ℕ} (h : n + n = m)
    (x : tupleCohomology K L (twoCoeff.{u} G) n) : (tupleSq K L n n m h).hom x =
      tupleCohomologyCup (scalarPairing (twoCoeff.{u} G)) cupSpans_left h x x := by
  obtain ⟨a, ha, rfl⟩ := exists_famClass x
  rw [tupleSq_famClass h le_rfl ha, ← famClass_cup cupSpans_left h a a ha]
  refine congrArg _ (Subtype.ext ?_)
  change Steenrod.cupWith Steenrod.ndiag (n - n) a.1 a.1 = Steenrod.cup 0 a.1 a.1
  rw [Nat.sub_self]
  funext k σ
  rw [Steenrod.cup, Steenrod.cupWith, Steenrod.cupWith, Steenrod.isHigherDiagonals_ndiag.zero,
    Steenrod.diag_zero]

end Square

section Naturality

variable {W₁ W₂ : Type u} {G₁ G₂ : Type} [Group G₁] [Group G₂] [MulAction G₁ W₁]
  [MulAction G₂ W₂] {K₁ L₁ : PreAbstractSimplicialComplex W₁}
  {K₂ L₂ : PreAbstractSimplicialComplex W₂}

/-- The pullback of an invariant family along an equivariant map of the vertices. -/
theorem pullC_mem (α : G₁ →* G₂) (f : W₁ → W₂) (hf : ∀ g w, f (g • w) = α g • f w)
    (hK : Carries f K₁ K₂) (hL : Carries f L₁ L₂) {a : Steenrod.Cochains (tupleSet K₂)}
    (ha : a ∈ invariantCochains G₂ K₂ L₂) :
    Steenrod.pullC (tupleSetMap f hK) a ∈ invariantCochains G₁ K₁ L₁ :=
  ⟨fun n g x y h => ha.1 n (α g) ⟨f ∘ x.1, hK.spans x.2⟩ ⟨f ∘ y.1, hK.spans y.2⟩
      (funext fun i => (congrArg f (congrFun h i)).trans (hf g (x.1 i))),
    fun n x h => ha.2 n ⟨f ∘ x.1, hK.spans x.2⟩ (hL.spans h)⟩

theorem cobd_pullC {K L : SSet.{u}} (g : K ⟶ L) (a : Steenrod.Cochains L) :
    Steenrod.cobd (Steenrod.pullC g a) = Steenrod.pullC g (Steenrod.cobd a) := by
  funext n σ
  cases n with
  | zero => rfl
  | succ n =>
    change ∑ j : Fin (n + 2), a n (g.app _ (K.δ j σ)) = ∑ j : Fin (n + 2), a n (L.δ j (g.app _ σ))
    exact Finset.sum_congr rfl fun j _ => congrArg (a n) (SSet.δ_naturality_apply g j σ)

/-- The pullback of an invariant cocycle. -/
def famPull (α : G₁ →* G₂) (f : W₁ → W₂) (hf : ∀ g w, f (g • w) = α g • f w)
    (hK : Carries f K₁ K₂) (hL : Carries f L₁ L₂) (a : invariantCocycles G₂ K₂ L₂) :
    invariantCocycles G₁ K₁ L₁ :=
  ⟨Steenrod.pullC (tupleSetMap f hK) a.1, pullC_mem α f hf hK hL a.2.1, by
    change Steenrod.cobd _ = 0
    rw [cobd_pullC, show Steenrod.cobd a.1 = 0 from a.2.2]
    rfl⟩

theorem tupleCohomologyMap_famClass (α : G₁ →* G₂) (f : W₁ → W₂)
    (hf : ∀ g w, f (g • w) = α g • f w) (hK : Carries f K₁ K₂) (hL : Carries f L₁ L₂)
    (hφ : ∀ g m, LinearMap.id (R := ZMod 2) (twoCoeff.{u} G₂ (α g) m) =
      twoCoeff.{u} G₁ g (LinearMap.id (R := ZMod 2) m)) (n : ℕ) (a : invariantCocycles G₂ K₂ L₂) :
    (tupleCohomologyMap α f hf hK hL LinearMap.id hφ n).hom (famClass n a) =
      famClass n (famPull α f hf hK hL a) :=
  tupleCohomologyMap_cocycleClass α f hf hK hL LinearMap.id hφ n (cocycleComponent n a)

/-- **Naturality of the Steenrod squares** along a map of the vertices equivariant along
`α : G₁ → G₂`. -/
theorem tupleSq_naturality (α : G₁ →* G₂) (f : W₁ → W₂)
    (hf : ∀ g w, f (g • w) = α g • f w) (hK : Carries f K₁ K₂) (hL : Carries f L₁ L₂)
    (hφ : ∀ g m, LinearMap.id (R := ZMod 2) (twoCoeff.{u} G₂ (α g) m) =
      twoCoeff.{u} G₁ g (LinearMap.id (R := ZMod 2) m)) (i n m : ℕ) (h : i + n = m) :
    tupleSq K₂ L₂ i n m h ≫ tupleCohomologyMap α f hf hK hL LinearMap.id hφ m =
      tupleCohomologyMap α f hf hK hL LinearMap.id hφ n ≫ tupleSq K₁ L₁ i n m h := by
  by_cases hi : i ≤ n
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨a, ha, rfl⟩ := exists_famClass x
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      tupleSq_famClass h hi ha, tupleCohomologyMap_famClass, tupleCohomologyMap_famClass,
      tupleSq_famClass (a := famPull α f hf hK hL a) h hi fun k hk =>
        funext fun σ => congrFun (ha k hk) _]
    exact congrArg _ (Subtype.ext (Steenrod.cupWith_pull (tupleSetMap f hK) _ a.1 a.1).symm)
  · rw [tupleSq_eq_zero h (not_le.1 hi), tupleSq_eq_zero h (not_le.1 hi), Limits.zero_comp,
      Limits.comp_zero]

end Naturality

section Connecting

variable {W : Type u} {G : Type} [Group G] [MulAction G W]
  {K L N : PreAbstractSimplicialComplex W}

theorem fam_congr {n : ℕ} {c : cochains K L (twoCoeff.{u} G) n}
    {d : cochains K N (twoCoeff.{u} G) n} (h : ∀ w, c.1 w = d.1 w) : fam c = fam d :=
  congrArg (Pi.single n) (funext fun w => congrArg ULift.down (h w))

/-- The connecting map on the class of an invariant cocycle `c` of `(L, N)` that is the restriction
of an invariant family `b` with `δb = e`. -/
theorem tripleConnecting_famClass (hLK : L ≤ K) (hNL : N ≤ L)
    (hinv : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans L w → Spans L (g • w)) {n : ℕ}
    (c : invariantCocycles G L N) {b : Steenrod.Cochains (tupleSet K)}
    (hb : b ∈ invariantCochains G K N) (e : invariantCocycles G K L)
    (hc : ∀ w : Tuple L n, b n (⟨w.1, w.2.mono hLK⟩ : Tuple K n) = c.1 n w)
    (he : e.1 = Steenrod.cobd b) :
    (tripleConnecting (twoCoeff.{u} G) hLK hNL hinv n).hom (famClass n c) =
      famClass (n + 1) e := by
  refine tripleConnecting_cocycleClass hLK hNL hinv (cocycleComponent n c) (component n ⟨b, hb⟩)
    (fun w => congrArg ULift.up (hc w)) (cocycleComponent (n + 1) e) fun w => ?_
  rw [coboundary_component]
  exact congrArg ULift.up (congrFun (congrFun he (n + 1)) w)

/-- **Stability**: the Steenrod squares commute with the connecting map
`Hⁿ(L, N; ℤ₂) → Hⁿ⁺¹(K, L; ℤ₂)` of a triple. -/
theorem tupleSq_connecting (hLK : L ≤ K) (hNL : N ≤ L)
    (hinv : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans L w → Spans L (g • w))
    (i n m : ℕ) (h : i + n = m) (h' : i + (n + 1) = m + 1) :
    tupleSq L N i n m h ≫ tripleConnecting (twoCoeff.{u} G) hLK hNL hinv m =
      tripleConnecting (twoCoeff.{u} G) hLK hNL hinv n ≫ tupleSq K L i (n + 1) (m + 1) h' := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨c, rfl⟩ := exists_cocycleClass x
  obtain ⟨b, e, hb, he⟩ := exists_triple_lift hLK hNL hinv c
  have hbc : fam e.1 = Steenrod.cobd (fam b) := by
    rw [cobd_fam]
    exact fam_congr he
  have hres : Steenrod.pullC (tupleSetMap id (Carries.id_of_le hLK)) (fam b) = fam c.1 := by
    funext k w
    by_cases hk : k = n
    · subst hk
      change fam b k _ = _
      rw [fam_self, fam_self]
      exact congrArg ULift.down (hb w)
    · change fam b k _ = _
      rw [fam_ne b k hk, fam_ne c.1 k hk]
      rfl
  have hconn : (tripleConnecting (twoCoeff.{u} G) hLK hNL hinv n).hom
      (cocycleClass L N (twoCoeff.{u} G) n c) = famClass (n + 1) (famCocycle e) := by
    rw [tripleConnecting_cocycleClass hLK hNL hinv c b hb e he, famClass_famCocycle]
  have hprod : ∀ j, Steenrod.cupWith Steenrod.ndiag j (fam b) (fam e.1) ∈
      invariantCochains G K L := fun j => cupWith_mem _ j cupSpans_right (fam_mem b) (fam_mem e.1)
  have hle : ∀ {a}, a ∈ invariantCochains G K L → a ∈ invariantCochains G K N := fun {a} ha =>
    ⟨ha.1, fun k x hx => ha.2 k x (hx.mono hNL)⟩
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, hconn]
  rcases lt_trichotomy i (n + 1) with hi | rfl | hi
  · have hi' : i ≤ n := by omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi'
    rw [tupleSq_famClass h' hi.le (famCocycle_degree e), ← famClass_famCocycle c,
      tupleSq_famClass h hi' (famCocycle_degree c), Nat.add_sub_cancel_left,
      show i + j + 1 - i = j + 1 by omega]
    refine tripleConnecting_famClass hLK hNL hinv _
      (b := Steenrod.cupWith Steenrod.ndiag (j + 1) (fam b) (fam e.1) +
        Steenrod.cupWith Steenrod.ndiag j (fam b) (fam b))
      (Submodule.add_mem _ (hle (hprod _)) (cupWith_mem _ j cupSpans_left (fam_mem b) (fam_mem b)))
      _ (fun w => ?_) ?_
    · change Steenrod.cupWith Steenrod.ndiag (j + 1) (fam b) (fam e.1) m _ +
        Steenrod.cupWith Steenrod.ndiag j (fam b) (fam b) m _ =
          Steenrod.cupWith Steenrod.ndiag j (fam c.1) (fam c.1) m w
      rw [(hprod (j + 1)).2 m _ w.2, zero_add, ← hres, Steenrod.cupWith_pull]
      rfl
    · change Steenrod.cupWith Steenrod.ndiag (j + 1) (fam e.1) (fam e.1) = _
      rw [hbc, map_add, Steenrod.cobd_cupWith_cobd ndiag_rel, add_assoc,
        Steenrod.add_self_mod_two, add_zero]
  · rw [tupleSq_famClass h' le_rfl (famCocycle_degree e), tupleSq_eq_zero h (Nat.lt_succ_self n),
      Nat.sub_self]
    refine Eq.trans (Eq.trans (congrArg _ (map_zero (famClass m)).symm)
      (tripleConnecting_famClass hLK hNL hinv 0 (hle (hprod 0)) (famSelf 0 (famCocycle e))
        (fun w => (hprod 0).2 m _ w.2) ?_)) rfl
    change Steenrod.cupWith Steenrod.ndiag 0 (fam e.1) (fam e.1) = _
    rw [Steenrod.cobd_cupWith _ ndiag_rel, hbc, Steenrod.cobd_cobd, Steenrod.cupWith_zero_right,
      add_zero]
    exact (add_zero _).symm
  · rw [tupleSq_eq_zero h' hi, tupleSq_eq_zero h (by omega)]
    exact map_zero _

end Connecting

end TopComb.CechBorel
