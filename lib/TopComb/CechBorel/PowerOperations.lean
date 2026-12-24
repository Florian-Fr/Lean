module

public import TopComb.CechBorel.PowerTuple
public import TopComb.CechBorel.ProjectiveDehomogenize

/-!
# Reduced powers in Čech–Borel cohomology

Let `p` be an odd prime and let `G` act on `X`, `B ⊆ A ⊆ X`. On classes of even degree the reduced
power `CechBorel.reducedPower A B i n m : Ȟⁿ_G(A, B; ℤ_p) → Ȟᵐ_G(A, B; ℤ_p)`, `m = n + 2 i (p - 1)`,
is the operation `Pⁱ` of Steenrod.

* `CechBorel.cohomologyInMap_reducedPower`: `Pⁱ` is natural.
* `CechBorel.reducedPower_zero`: `P⁰ = 1`.
* `CechBorel.of_reducedPower_top`: `Pⁱ x = xᵖ` for `x` of degree `2 i`.
* `CechBorel.reducedPower_eq_zero`: `Pⁱ x = 0` for `x` of degree `n < 2 i`.
* `CechBorel.reducedPower_cup`: the Cartan formula.

The operations are constructed from the natural operations on cocycles of
`TopComb.ReducedPower.power`; `CechBorel.rawPower` is the operation before the normalization.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Finset TopComb.Smith TopComb.Cech Pointwise

namespace TopComb.CechBorel

universe u

section Raw

variable {p : ℕ} [Fact p.Prime] {G : Type} {X : Type u} [Group G] [MulAction G X]
  [TopologicalSpace X] (A B : Set X)

variable (p G) in
/-- The power operations on the diagram of the cohomology of the Borel nerves. -/
def rawPowerDiagram (k m : ℕ) :
    cohomologyInDiagram A B (trivialCoeff G (Fp.{u} p)) k ⟶
      cohomologyInDiagram A B (trivialCoeff G (Fp.{u} p)) m where
  app 𝒰 := tuplePower (borelNerve 𝒰 A) (borelNerve 𝒰 B) k m
  naturality _ _ g :=
    (tuplePower_naturality (MonoidHom.id G) _
      (isBorelProjection_projection (leOfHom g)).map_borelVertex_smul
      ((isBorelProjection_projection (leOfHom g)).carries subset_rfl)
      ((isBorelProjection_projection (leOfHom g)).carries subset_rfl)
      (CoeffHom.id (trivialCoeff G (Fp.{u} p))).map_smul' k m).symm

/-- **The power operation** `Ȟᵏ_G(A, B; ℤ_p) ⟶ Ȟᵐ_G(A, B; ℤ_p)`, before the normalization. -/
def rawPower (k m : ℕ) : cohomologyIn A B (trivialCoeff G (Fp.{u} p)) k ⟶
    cohomologyIn A B (trivialCoeff G (Fp.{u} p)) m :=
  colimMap (rawPowerDiagram p G A B k m)

variable {A B}

/-- The power operation on a class of a covering. -/
@[reassoc]
theorem toCohomologyIn_rawPower (k m : ℕ) (𝒰 : GCovering G X) :
    toCohomologyIn A B (trivialCoeff G (Fp.{u} p)) k 𝒰 ≫ rawPower A B k m =
      tuplePower (borelNerve 𝒰 A) (borelNerve 𝒰 B) k m ≫
        toCohomologyIn A B (trivialCoeff G (Fp.{u} p)) m 𝒰 :=
  ι_colimMap _ _

theorem rawPower_toCohomologyIn (k m : ℕ) (𝒰 : GCovering G X)
    (x : nerveCohomology 𝒰 A B (trivialCoeff G (Fp.{u} p)) k) :
    (rawPower A B k m).hom ((toCohomologyIn A B (trivialCoeff G (Fp.{u} p)) k 𝒰).hom x) =
      (toCohomologyIn A B (trivialCoeff G (Fp.{u} p)) m 𝒰).hom
        ((tuplePower (borelNerve 𝒰 A) (borelNerve 𝒰 B) k m).hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (toCohomologyIn_rawPower k m 𝒰)) x

/-- The operation to a degree `m > p k` is zero. -/
theorem rawPower_eq_zero_of_gt {k m : ℕ} (h : p * k < m) :
    rawPower (p := p) (G := G) A B k m = 0 :=
  cohomologyIn_hom_ext fun 𝒰 => by
    rw [toCohomologyIn_rawPower, tuplePower_eq_zero_of_gt h, zero_comp, comp_zero]

/-- **The Cartan formula** before the normalization. -/
theorem rawPower_cup (hp : p ≠ 2) {B₁ B₂ B₃ : Set X} (hB : B₃ ⊆ B₁ ∪ B₂) {k l n s m : ℕ}
    (h : k + l = n) (hm : n + 2 * s * (p - 1) = m) (hk : Even k) (hl : Even l)
    (hd : ∀ i : Fin (s + 1), (k + 2 * i * (p - 1)) + (l + 2 * (s - i) * (p - 1)) = m)
    (x : cohomologyIn A B₁ (trivialCoeff G (Fp.{u} p)) k)
    (y : cohomologyIn A B₂ (trivialCoeff G (Fp.{u} p)) l) :
    (rawPower A B₃ n m).hom (cup (scalarPairing (trivialCoeff G (Fp.{u} p))) A hB h x y) =
      ∑ i : Fin (s + 1), cup (scalarPairing (trivialCoeff G (Fp.{u} p))) A hB (hd i)
        ((rawPower A B₁ k (k + 2 * i * (p - 1))).hom x)
        ((rawPower A B₂ l (l + 2 * (s - i) * (p - 1))).hom y) := by
  obtain ⟨𝒰, x, y, rfl, rfl⟩ := exists_toCohomologyIn_eq₂ x y
  rw [cup_toCohomologyIn, rawPower_toCohomologyIn, nerveCup, tuplePower_cup hp _ h hm hk hl hd,
    map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [rawPower_toCohomologyIn, rawPower_toCohomologyIn, cup_toCohomologyIn]
  rfl

/-- The operation without change of the degree on a product. -/
theorem rawPower_cup_self (hp : p ≠ 2) {B₁ B₂ B₃ : Set X} (hB : B₃ ⊆ B₁ ∪ B₂) {k l n : ℕ}
    (h : k + l = n) (hk : Even k) (hl : Even l)
    (x : cohomologyIn A B₁ (trivialCoeff G (Fp.{u} p)) k)
    (y : cohomologyIn A B₂ (trivialCoeff G (Fp.{u} p)) l) :
    (rawPower A B₃ n n).hom (cup (scalarPairing (trivialCoeff G (Fp.{u} p))) A hB h x y) =
      cup (scalarPairing (trivialCoeff G (Fp.{u} p))) A hB h ((rawPower A B₁ k k).hom x)
        ((rawPower A B₂ l l).hom y) := by
  have hd : ∀ a ≤ 0, (k + 2 * a * (p - 1)) + (l + 2 * (0 - a) * (p - 1)) = n := fun a ha => by
    rw [Nat.le_zero.1 ha, Nat.mul_zero, Nat.zero_mul]
    exact h
  have e := rawPower_cup (s := 0) hp hB h (by rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]) hk hl
    (fun i => hd i (Nat.lt_succ_iff.1 i.2)) x y
  rw [e, Fin.sum_univ_one]
  have key : ∀ (a b : ℕ) (h' : a + b = n), a = k → b = l →
      cup (scalarPairing (trivialCoeff G (Fp.{u} p))) A hB h' ((rawPower A B₁ k a).hom x)
        ((rawPower A B₂ l b).hom y) = cup (scalarPairing (trivialCoeff G (Fp.{u} p))) A hB h
          ((rawPower A B₁ k k).hom x) ((rawPower A B₂ l l).hom y) := by
    rintro a b h' rfl rfl
    rfl
  exact key _ _ _ (by simp) (by simp)

end Raw

section Naturality

variable {p : ℕ} [Fact p.Prime] {G₁ G₂ : Type} [Group G₁] [Group G₂] {X Y : Type u}
  [TopologicalSpace X] [TopologicalSpace Y] [MulAction G₁ X] [MulAction G₂ Y] {α : G₁ →* G₂}
  {f : X → Y} {A B : Set X} {A' B' : Set Y}

/-- **Naturality of the power operations** along a map `f : (X; A, B) → (Y; A', B')` equivariant
along `α : G₁ → G₂`. -/
@[reassoc]
theorem rawPower_naturality (hf : Continuous f) (hfe : ∀ g x, f (g • x) = α g • f x)
    (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') (k m : ℕ) :
    rawPower A' B' k m ≫ cohomologyInMap α hf hfe hA hB
        (CoeffHom.ofTrivial α (LinearMap.id (M := Fp.{u} p))) m =
      cohomologyInMap α hf hfe hA hB
        (CoeffHom.ofTrivial α (LinearMap.id (M := Fp.{u} p))) k ≫ rawPower A B k m := by
  refine cohomologyIn_hom_ext fun 𝒰 => ?_
  obtain ⟨r, hr⟩ := exists_isBorelProjection_comapAlong hf hfe 𝒰
  rw [toCohomologyIn_rawPower_assoc, toCohomologyIn_cohomologyInMap hf hfe hr,
    toCohomologyIn_cohomologyInMap_assoc hf hfe hr, toCohomologyIn_rawPower, ← Category.assoc,
    ← Category.assoc]
  exact congrArg (· ≫ _) (tuplePower_naturality α _ hr.map_borelVertex_smul (hr.carries hA)
    (hr.carries hB) _ k m)

end Naturality

section Scalar

variable (p : ℕ) [Fact p.Prime]

theorem exists_rawPower_self {k : ℕ} (hk : Even k) : ∃ s : ZMod p, s ≠ 0 ∧
    ∀ {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X] {A B : Set X}
      (x : cohomologyIn A B (trivialCoeff G (Fp.{u} p)) k), (rawPower A B k k).hom x = s • x := by
  obtain ⟨s, hs, h⟩ := exists_tuplePower_self.{u} p hk
  refine ⟨s, hs, fun {G _ X _ _ A B} x => ?_⟩
  obtain ⟨𝒰, x, rfl⟩ := exists_toCohomologyIn_eq x
  rw [rawPower_toCohomologyIn, h, map_smul]

/-- **The power operations without change of the degree**: for one scalar `c ≠ 0` in `ℤ_p` they are
the multiplications by `cʲ` in degree `2 j`. -/
theorem exists_powerScalar (hp : p ≠ 2) : ∃ c : ZMod p, c ≠ 0 ∧ ∀ (j k : ℕ), k = 2 * j →
    ∀ {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X] {A B : Set X}
      (x : cohomologyIn A B (trivialCoeff G (Fp.{u} p)) k),
      (rawPower A B k k).hom x = c ^ j • x := by
  obtain ⟨c, hc, h₂⟩ := exists_rawPower_self.{u} p (k := 2) even_two
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} p (G := Multiplicative (ZMod p))
    (by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])
  refine ⟨c, hc, fun j => ?_⟩
  suffices H : ∀ s : ZMod p, s ≠ 0 → (∀ {G : Type} [Group G] {X : Type u} [TopologicalSpace X]
      [MulAction G X] {A B : Set X} (x : cohomologyIn A B (trivialCoeff G (Fp.{u} p)) (2 * j)),
      (rawPower A B (2 * j) (2 * j)).hom x = s • x) → s = c ^ j by
    rintro k rfl
    obtain ⟨s, h₀, hs⟩ := exists_rawPower_self.{u} p (even_two_mul j)
    rwa [H s h₀ hs] at hs
  have hinj : ∀ (n : ℕ) (a b : ZMod p), a • W.w n = b • W.w n → a = b := fun n a b h => by
    rw [← sub_eq_zero, ← sub_smul] at h
    exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right (W.ne_zero n))
  have hmul : ∀ {k l n : ℕ} (h : k + l = n) (_ : Even k) (_ : Even l) {a b r : ZMod p},
      (∀ x : HBG.{u} p (Multiplicative (ZMod p)) k, (rawPower _ _ k k).hom x = a • x) →
      (∀ x : HBG.{u} p (Multiplicative (ZMod p)) l, (rawPower _ _ l l).hom x = b • x) →
      (∀ x : HBG.{u} p (Multiplicative (ZMod p)) n, (rawPower _ _ n n).hom x = r • x) →
      r = a * b := fun {k l n} h hk hl {a b r} ha hb hr => by
    have e := rawPower_cup_self (p := p) hp (Set.empty_subset _) h hk hl (W.w k) (W.w l)
    rw [ha, hb, map_smul, LinearMap.map_smul₂, smul_smul, W.mul h (Or.inr (Or.inl hk)), hr] at e
    exact (hinj _ _ _ e).trans (mul_comm b a)
  induction j with
  | zero =>
    intro s h₀ hs
    exact ((mul_eq_left₀ h₀).1 (hmul (k := 2 * 0) (l := 2 * 0) (n := 2 * 0) rfl (even_two_mul 0)
      (even_two_mul 0) hs hs hs).symm).trans (pow_zero c).symm
  | succ j ih =>
    intro s _ hs
    obtain ⟨t, h₀, ht⟩ := exists_rawPower_self.{u} p (even_two_mul j)
    obtain rfl := ih t h₀ ht
    exact (hmul (by ring) (even_two_mul j) even_two ht h₂ hs).trans (pow_succ c j).symm

/-- **The scalar** in `exists_powerScalar`, for `p` odd. -/
def powerScalar : ZMod p :=
  if hp : p ≠ 2 then (exists_powerScalar.{u} p hp).choose else 1

theorem powerScalar_ne_zero : powerScalar.{u} p ≠ 0 := by
  rw [powerScalar]
  split_ifs with hp
  · exact (exists_powerScalar.{u} p hp).choose_spec.1
  · exact one_ne_zero

variable {p}

theorem rawPower_self (hp : p ≠ 2) {k : ℕ} (hk : Even k) {G : Type} [Group G] {X : Type u}
    [TopologicalSpace X] [MulAction G X] {A B : Set X}
    (x : cohomologyIn A B (trivialCoeff G (Fp.{u} p)) k) :
    (rawPower A B k k).hom x = powerScalar.{u} p ^ (k / 2) • x := by
  rw [powerScalar, dite_eq_left hp]
  exact (exists_powerScalar.{u} p hp).choose_spec.2 (k / 2) k
    (Nat.two_mul_div_two_of_even hk).symm x

end Scalar

section Reduced

variable {p : ℕ} [Fact p.Prime] {G : Type} {X : Type u} [Group G] [MulAction G X]
  [TopologicalSpace X] (A B : Set X)

/-- **The reduced power** `Pⁱ : Ȟⁿ_G(A, B; ℤ_p) ⟶ Ȟᵐ_G(A, B; ℤ_p)`, `m = n + 2 i (p - 1)`, in
Čech–Borel cohomology, for `n` even and `p` odd. -/
def reducedPower (i n m : ℕ) (_h : n + 2 * i * (p - 1) = m) :
    cohomologyIn A B (trivialCoeff G (Fp.{u} p)) n ⟶
      cohomologyIn A B (trivialCoeff G (Fp.{u} p)) m :=
  (powerScalar.{u} p)⁻¹ ^ (n / 2 - i) • rawPower A B n m

variable {A B}

theorem reducedPower_apply {i n m : ℕ} (h : n + 2 * i * (p - 1) = m)
    (x : cohomologyIn A B (trivialCoeff G (Fp.{u} p)) n) : (reducedPower A B i n m h).hom x =
      (powerScalar.{u} p)⁻¹ ^ (n / 2 - i) • (rawPower A B n m).hom x :=
  rfl

/-- **`P⁰` is the identity** on classes of even degree. -/
theorem reducedPower_zero (hp : p ≠ 2) {n : ℕ} (hn : Even n) (h : n + 2 * 0 * (p - 1) = n)
    (x : cohomologyIn A B (trivialCoeff G (Fp.{u} p)) n) :
    (reducedPower A B 0 n n h).hom x = x := by
  rw [reducedPower_apply, rawPower_self hp hn, smul_smul, Nat.sub_zero, ← mul_pow,
    inv_mul_cancel₀ (powerScalar_ne_zero p), one_pow, one_smul]

/-- **`Pⁱ x = 0`** for `x` of degree `n < 2 i`. -/
theorem reducedPower_eq_zero {i n m : ℕ} (h : n + 2 * i * (p - 1) = m) (hi : n < 2 * i) :
    reducedPower (p := p) (G := G) A B i n m h = 0 := by
  have hP : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hm : p * n < m := by
    rw [← h, show p * n = n + n * (p - 1) by
      rw [Nat.mul_sub_one, Nat.mul_comm n p, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left n
        (Fact.out : p.Prime).pos)]]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hi hP) n
  rw [reducedPower, rawPower_eq_zero_of_gt hm, smul_zero]

/-- **The Cartan formula** `Pˢ(x ∪ y) = ∑ᵢ Pⁱ x ∪ Pˢ⁻ⁱ y` in Čech–Borel cohomology, for classes
`x ∈ Ȟᵏ_G(A, B₁; ℤ_p)` and `y ∈ Ȟˡ_G(A, B₂; ℤ_p)` of even degrees and `B₃ ⊆ B₁ ∪ B₂`. -/
theorem reducedPower_cup (hp : p ≠ 2) {B₁ B₂ B₃ : Set X} (hB : B₃ ⊆ B₁ ∪ B₂) {k l n s m : ℕ}
    (h : k + l = n) (hm : n + 2 * s * (p - 1) = m) (hk : Even k) (hl : Even l)
    (hd : ∀ i : Fin (s + 1), (k + 2 * i * (p - 1)) + (l + 2 * (s - i) * (p - 1)) = m)
    (x : cohomologyIn A B₁ (trivialCoeff G (Fp.{u} p)) k)
    (y : cohomologyIn A B₂ (trivialCoeff G (Fp.{u} p)) l) :
    (reducedPower A B₃ s n m hm).hom
        (cup (scalarPairing (trivialCoeff G (Fp.{u} p))) A hB h x y) =
      ∑ i : Fin (s + 1), cup (scalarPairing (trivialCoeff G (Fp.{u} p))) A hB (hd i)
        ((reducedPower A B₁ i k _ rfl).hom x) ((reducedPower A B₂ (s - i) l _ rfl).hom y) := by
  rw [reducedPower_apply, rawPower_cup hp hB h hm hk hl hd, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : k < 2 * i
  · have e₁ := reducedPower_eq_zero (p := p) (G := G) (A := A) (B := B₁) rfl hi
    have e₂ := (smul_eq_zero.1 e₁).resolve_left
      (pow_ne_zero _ (inv_ne_zero (powerScalar_ne_zero p)))
    rw [e₁, e₂]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, smul_zero]
  by_cases hj : l < 2 * (s - i)
  · have e₁ := reducedPower_eq_zero (p := p) (G := G) (A := A) (B := B₂) rfl hj
    have e₂ := (smul_eq_zero.1 e₁).resolve_left
      (pow_ne_zero _ (inv_ne_zero (powerScalar_ne_zero p)))
    rw [e₁, e₂]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, smul_zero]
  rw [reducedPower_apply, reducedPower_apply, map_smul, LinearMap.map_smul₂, smul_smul, ← pow_add]
  refine congrArg (fun a => (powerScalar.{u} p)⁻¹ ^ a • _) ?_
  have := i.2
  obtain ⟨k, rfl⟩ := hk
  obtain ⟨l, rfl⟩ := hl
  omega

end Reduced

section ReducedNaturality

variable {p : ℕ} [Fact p.Prime] {G₁ G₂ : Type} [Group G₁] [Group G₂] {X Y : Type u}
  [TopologicalSpace X] [TopologicalSpace Y] [MulAction G₁ X] [MulAction G₂ Y] {α : G₁ →* G₂}
  {f : X → Y} {A B : Set X} {A' B' : Set Y}

/-- **Naturality of the reduced powers**: `f^* Pⁱ = Pⁱ f^*` for a map `f : (X; A, B) →
(Y; A', B')` equivariant along `α : G₁ → G₂`. -/
theorem reducedPower_naturality (hf : Continuous f) (hfe : ∀ g x, f (g • x) = α g • f x)
    (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') {i n m : ℕ} (h : n + 2 * i * (p - 1) = m) :
    reducedPower A' B' i n m h ≫ cohomologyInMap α hf hfe hA hB
        (CoeffHom.ofTrivial α (LinearMap.id (M := Fp.{u} p))) m =
      cohomologyInMap α hf hfe hA hB
        (CoeffHom.ofTrivial α (LinearMap.id (M := Fp.{u} p))) n ≫ reducedPower A B i n m h := by
  rw [reducedPower, reducedPower, Linear.smul_comp, Linear.comp_smul, rawPower_naturality]

theorem cohomologyInMap_reducedPower (hf : Continuous f) (hfe : ∀ g x, f (g • x) = α g • f x)
    (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') {i n m : ℕ} (h : n + 2 * i * (p - 1) = m)
    (x : cohomologyIn A' B' (trivialCoeff G₂ (Fp.{u} p)) n) :
    (cohomologyInMap α hf hfe hA hB (CoeffHom.ofTrivial α LinearMap.id) m).hom
        ((reducedPower A' B' i n m h).hom x) =
      (reducedPower A B i n m h).hom
        ((cohomologyInMap α hf hfe hA hB (CoeffHom.ofTrivial α LinearMap.id) n).hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (reducedPower_naturality hf hfe hA hB h)) x

end ReducedNaturality

section Top

variable {p : ℕ} [Fact p.Prime] {G : Type} {X : Type u} [Group G] [MulAction G X]
  [TopologicalSpace X]

/-- The class of a cocycle of a covering, in the ring `Ȟ_G^*(X; ℤ_p)`, in a second numbering of the
degree. -/
theorem of_toCohomologyIn_cast (𝒰 : GCovering G X) {k n : ℕ} (h : n = k)
    (c : cocycles (borelNerve 𝒰 Set.univ) (borelNerve 𝒰 ∅) (trivialCoeff G (Fp.{u} p)) k)
    (c' : cocycles (borelNerve 𝒰 Set.univ) (borelNerve 𝒰 ∅) (trivialCoeff G (Fp.{u} p)) n)
    (hc : ∀ w, c'.1.1 w = c.1.1 (w.comp (ReducedPower.seg k 0 n))) :
    DirectSum.of (BorelGroup p G X) n ((toCohomologyIn _ _ _ n 𝒰).hom (cocycleClass _ _ _ n c')) =
      DirectSum.of (BorelGroup p G X) k
        ((toCohomologyIn _ _ _ k 𝒰).hom (cocycleClass _ _ _ k c)) := by
  subst h
  have : c' = c := Subtype.ext (Subtype.ext (funext fun w => (hc w).trans (by
    rw [ReducedPower.seg_self]
    rfl)))
  rw [this]

/-- **The top operation is the `p`-th power** in the ring `Ȟ_G^*(X; ℤ_p)`: `Pⁱ x = xᵖ` for `x` of
degree `2 i`. -/
theorem of_reducedPower_top {i n m : ℕ} (hn : n = 2 * i) (h : n + 2 * i * (p - 1) = m)
    (x : BorelGroup p G X n) :
    DirectSum.of (BorelGroup p G X) m ((reducedPower Set.univ ∅ i n m h).hom x) =
      DirectSum.of (BorelGroup p G X) n x ^ p := by
  obtain rfl : m = p * n := by
    rw [← h, ← hn, Nat.mul_sub_one, Nat.mul_comm n p, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left n
        (Fact.out : p.Prime).pos)]
  obtain ⟨𝒰, x, rfl⟩ := exists_toCohomologyIn_eq x
  obtain ⟨c, rfl⟩ := exists_cocycleClass x
  rw [reducedPower_apply, show n / 2 - i = 0 by omega, pow_zero, one_smul, rawPower_toCohomologyIn,
    tuplePower_top (hn ▸ even_two_mul i)]
  have key : ∀ (N : ℕ) (hN : N ≠ 0), DirectSum.of (BorelGroup p G X) (N * n)
      ((toCohomologyIn _ _ _ (N * n) 𝒰).hom (cocycleClass _ _ _ _ (cupPowerCocycle N hN c))) =
        DirectSum.of (BorelGroup p G X) n
          ((toCohomologyIn _ _ _ n 𝒰).hom (cocycleClass _ _ _ n c)) ^ N := by
    intro N hN
    induction N, Nat.pos_of_ne_zero hN using Nat.le_induction with
    | base =>
      rw [pow_one]
      exact of_toCohomologyIn_cast 𝒰 (Nat.one_mul n) c _ (cupPowerCocycle_one_apply c)
    | succ N hN' ih =>
      have hN₀ : N ≠ 0 := by omega
      rw [pow_succ, ← ih hN₀, cupPowerCocycle_succ hN₀, borelOf_mul_of_eq (Nat.succ_mul N n).symm]
      refine congrArg _ ?_
      rw [borelCup, cup_toCohomologyIn, nerveCup, tupleCohomologyCup_cocycleClass]
  exact key p _

end Top

end TopComb.CechBorel
