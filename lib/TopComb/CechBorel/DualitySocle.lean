module

public import TopComb.CechBorel.DualityCoordinates

/-!
# Socle classes of the fixed point set

Let `(X, A)` be a Poincaré duality pair over `ℤ_p` of formal dimension `n` with an action of a group
`G` of prime order `p` such that `X` is totally nonhomologous to zero, let `Y` be a space with the
trivial action, and let `f : (Y, B) → (X, A)` be an equivariant map that induces isomorphisms
`Ȟᵐ_G(X, A; ℤ_p) → Ȟᵐ_G(Y, B; ℤ_p)` and `Ȟᵐ_G(X; ℤ_p) → Ȟᵐ_G(Y; ℤ_p)` in the degrees `m > n`. The
example is the inclusion of the fixed point set, by Theorem VII.1.5 of Bredon, *Introduction to
Compact Transformation Groups*.

For an open and closed connected `C ⊆ Y`, a class of `Ȟ^*(C, B ∩ C; ℤ_p)` is a *socle class* if its
products with all classes of positive degree of `C` are zero (`Cech.IsSocle`). The main result is
`CechBorel.exists_eigenvalue`. It is used in `TopComb.CechBorel.DualityFixed` to show that two socle
classes that are not zero have the same degree and are proportional.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb

universe u

/-- **Socle classes**: the products with all classes of positive degree vanish. -/
def Cech.IsSocle {k : Type} [Field k] {X : Type u} [TopologicalSpace X] {A : Set X} {q : ℕ}
    (b : PairGroup k X A q) : Prop :=
  ∀ i > 0, ∀ (n : ℕ) (h : i + q = n) (u : PairGroup k X ∅ i), Cech.pairCup h u b = 0

namespace CechBorel

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G X] [MulAction G Y] {A : Set X} {B : Set Y}

section Pull

variable {f : Y → X} (hf : Continuous f) (hfe : ∀ (g : G) y, f (g • y) = g • f y)
  (hAB : B ⊆ f ⁻¹' A)

/-- **The map of an equivariant map of pairs** `f : (Y, B) → (X, A)`. -/
def pairPull (m : ℕ) : HG p G A m →ₗ[ZMod p] HG p G B m :=
  (cohomologyInMap (MonoidHom.id G) hf hfe (Set.subset_univ _) hAB (CoeffHom.id _) m).hom

theorem pairPull_cup {i j n : ℕ} (h : i + j = n) (b : BorelGroup p G X i) (z : HG p G A j) :
    pairPull hf hfe hAB n (pairCup h b z) =
      pairCup h (pairPull hf hfe (Set.empty_subset _) i b) (pairPull hf hfe hAB j z) :=
  cohomologyInMap_cup hf hfe _ _ _ _ _ _ _ _ _ _ _ (fun _ _ => rfl) h b z

theorem pairPull_act {i j n : ℕ} (h : i + j = n) (w : HBG.{u} p G i) (z : HG p G A j) :
    pairPull hf hfe hAB n (act Set.univ A (trivialCoeff G (Fp.{u} p)) h w z) =
      act Set.univ B (trivialCoeff G (Fp.{u} p)) h w (pairPull hf hfe hAB j z) :=
  cohomologyInMap_act hf hfe _ _ _ h w z

theorem pairPull_wAct (W : ClassifyingGenerators.{u} p G) {m i : ℕ} (z : HG p G A i) :
    pairPull hf hfe hAB m (wAct W m i z) = wAct W m i (pairPull hf hfe hAB i z) := by
  by_cases h : i ≤ m
  · rw [wAct_eq W (Nat.sub_add_cancel h), wAct_eq W (Nat.sub_add_cancel h), pairPull_act]
  · rw [wAct, wAct, dite_eq_right h, dite_eq_right h, LinearMap.zero_apply, LinearMap.zero_apply,
      map_zero]

/-- The restriction to the fibre is natural. -/
theorem toCech_pairPull {m : ℕ} (z : HG p G A m) :
    (toCech (G := G) B (Fp.{u} p) m).hom (pairPull hf hfe hAB m z) =
      relMap hf hAB m ((toCech (G := G) A (Fp.{u} p) m).hom z) := by
  have h₁ := trivialGroupIso_naturality (M := Fp.{u} p) hf hAB m
  have hone : ∀ {V : Type u} [MulAction G V] (g : PUnit.{1}) (x : V),
      id (g • x) = (1 : PUnit.{1} →* G) g • id x := fun _ x => (one_smul G x).symm
  have h₂ := cohomologyInMap_comp (α := (1 : PUnit.{1} →* G)) (β := MonoidHom.id G)
    (f := (id : Y → Y)) (f' := f) (A := Set.univ) (A' := Set.univ)
    (A'' := Set.univ) (B := B) (B' := B) (B'' := A) continuous_id hone hf hfe hf
    (fun g x => (congrArg f (hone g x)).trans (hfe _ _)) subset_rfl
    subset_rfl (Set.subset_univ _) hAB (Set.subset_univ _) hAB
    (CoeffHom.id (trivialCoeff G (Fp.{u} p))) (CoeffHom.ofTrivial _ LinearMap.id) m
  have h₃ := cohomologyInMap_comp (α := MonoidHom.id PUnit.{1}) (β := (1 : PUnit.{1} →* G))
    (f := f) (f' := (id : X → X)) (A := Set.univ) (A' := Set.univ)
    (A'' := Set.univ) (B := B) (B' := A) (B'' := A) hf (fun _ _ => rfl) continuous_id hone hf
    (fun g x => (congrArg f (hone g x)).trans (hfe _ _)) (Set.subset_univ _) hAB subset_rfl
    subset_rfl (Set.subset_univ _) hAB (CoeffHom.ofTrivial (M₂ := Fp.{u} p) _ LinearMap.id)
    (CoeffHom.id (trivialCoeff PUnit.{1} (Fp.{u} p))) m
  have e₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h₂.symm.trans h₃)) z
  have e₁ := fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h₁) x
  exact (congrArg (trivialGroupIso B (Fp.{u} p) m).hom.hom e₂).trans (e₁ _)

end Pull

section Base

variable (hY : ∀ (g : G) (y : Y), g • y = y)

/-- **The map along the projection of a space with trivial action is multiplicative.** -/
theorem fromBase_pairCup {i j n : ℕ} (h : i + j = n) (u : PairGroup (ZMod p) Y ∅ i)
    (x : PairGroup (ZMod p) Y B j) : (fromBase (G := G) p B hY n).hom (Cech.pairCup h u x) =
      pairCup h ((fromBase (G := G) p (∅ : Set Y) hY i).hom u)
        ((fromBase (G := G) p B hY j).hom x) := by
  have e : ∀ {D : Set Y} {m : ℕ} (x : PairGroup (ZMod p) Y D m),
      (trivialGroupIso D (Fp.{u} p) m).hom.hom ((trivialGroupIso D (Fp.{u} p) m).inv.hom x) = x :=
    fun {D m} x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (trivialGroupIso D (Fp.{u} p) m).inv_hom_id) x
  have e' : ∀ x, (trivialGroupIso B (Fp.{u} p) n).inv.hom
      ((trivialGroupIso B (Fp.{u} p) n).hom.hom x) = x := fun x =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (trivialGroupIso B (Fp.{u} p) n).hom_inv_id) x
  have e₁ : (trivialGroupIso B (Fp.{u} p) n).inv.hom (Cech.pairCup h u x) =
      cup (scalarPairing (trivialCoeff PUnit.{1} (Fp.{u} p))) Set.univ
        Set.subset_union_right h ((trivialGroupIso (∅ : Set Y) (Fp.{u} p) i).inv.hom u)
          ((trivialGroupIso B (Fp.{u} p) j).inv.hom x) := by
    refine Eq.trans (congrArg _ ?_) (e' _)
    exact ((trivialGroupIso_cup _ _ h _ _).trans (congrArg₂ (fun a b => Cech.pairCup h a b)
      (e u) (e x))).symm
  refine (congrArg _ e₁).trans ?_
  exact cohomologyInMap_cup (α := (1 : G →* PUnit.{1})) continuous_id
    (fun g x => hY g x : ∀ (g : G) (x : Y), id (g • x) = (1 : G →* PUnit.{1}) g • id x)
    (scalarPairing (trivialCoeff G (Fp.{u} p))) _ _ Set.subset_union_right subset_rfl
    subset_rfl subset_rfl subset_rfl (CoeffHom.ofTrivial _ LinearMap.id)
    (CoeffHom.ofTrivial _ LinearMap.id) (CoeffHom.ofTrivial _ LinearMap.id) (fun _ _ => rfl) h _ _

variable [T2Space Y] (hG : Nat.card G = p) (W : ClassifyingGenerators.{u} p G)

omit [TopologicalSpace Y] [T2Space Y] in
include hY in
theorem smul_subset_of_trivial (B : Set Y) (g : G) : g • B ⊆ B := by
  rintro _ ⟨x, hx, rfl⟩
  change g • x ∈ B
  rwa [hY g x]

omit [T2Space Y] in
include hY in
theorem continuousConstSMul_of_trivial : ContinuousConstSMul G Y :=
  ⟨fun g => continuous_id.congr fun x => (hY g x).symm⟩

include hG in
/-- **The expansion of a class for a trivial action.** -/
theorem exists_sum_fromBase {m : ℕ} (y : HG p G B m) :
    ∃ x : ∀ i, PairGroup (ZMod p) Y B i,
      ∑ i ∈ Finset.range (m + 1), wAct W m i ((fromBase (G := G) p B hY i).hom (x i)) = y :=
  have := continuousConstSMul_of_trivial hY
  ⟨_, sum_wAct_coord W hG (smul_subset_of_trivial hY B) (fun i => (fromBase p B hY i).hom)
    (toCech_fromBase hY) m y⟩

include hG in
/-- The map `b ↦ w_{m−i} · b` is injective for a trivial action, and its values for different `i`
are linearly independent. -/
theorem eq_zero_of_wAct_fromBase {m i : ℕ} (hi : i ≤ m) {b : PairGroup (ZMod p) Y B i} {j : ℕ}
    {b' : PairGroup (ZMod p) Y B j} (hj : j ≤ m) (hij : i ≠ j) (h : wAct W m i
      ((fromBase (G := G) p B hY i).hom b) = wAct W m j ((fromBase (G := G) p B hY j).hom b')) :
    b = 0 := by
  have := continuousConstSMul_of_trivial hY
  have h₁ := fun {i} (hi : i ≤ m) b => coord_wAct_lift W hG (smul_subset_of_trivial hY B)
    (fun i => (fromBase p B hY i).hom) (toCech_fromBase hY) (n := i) hi b
  have h₂ := coord_wAct_lift W hG (smul_subset_of_trivial hY B)
    (fun i => (fromBase p B hY i).hom) (toCech_fromBase hY) (n := i) hj b'
  exact ((h₁ hi b).2 rfl).symm.trans ((congrArg _ h).trans (h₂.1 hij.symm))

include hG in
theorem injective_wAct_fromBase {m i : ℕ} (hi : i ≤ m) :
    Function.Injective fun b : PairGroup (ZMod p) Y B i =>
      wAct W m i ((fromBase (G := G) p B hY i).hom b) := by
  have := continuousConstSMul_of_trivial hY
  have h₁ := fun b => (coord_wAct_lift W hG (smul_subset_of_trivial hY B)
    (fun i => (fromBase p B hY i).hom) (toCech_fromBase hY) (n := i) hi b).2 rfl
  exact fun b b' h => (h₁ b).symm.trans ((congrArg _ h).trans (h₁ b'))

end Base

section Socle

variable [T2Space Y] [ParacompactSpace Y] (hY : ∀ (g : G) (y : Y), g • y = y)
  (W : ClassifyingGenerators.{u} p G) (hB : IsClosed B) {C : Set Y} (hC : IsClopen C)
  [ConnectedSpace C] (hG : Nat.card G = p)

include hG in
/-- **The products of socle classes with equivariant classes**: a class `h` of degree `j` of `Y`
acts on `w_{m−q} · b`, for the socle classes `b` of `C` of all degrees `q`, as a multiple `κ w_j` of
`w_j`, where `κ` depends only on `h`. -/
theorem exists_eigenvalue {j : ℕ} (h : BorelGroup p G Y j) : ∃ κ : ZMod p, ∀ {m q : ℕ} (_ : q ≤ m)
    (b : PairGroup (ZMod p) C (Subtype.val ⁻¹' B) q), IsSocle b →
      pairCup rfl h (wAct W m q ((fromBase (G := G) p B hY q).hom (extendZero hB hC q b))) =
        κ • act Set.univ B (trivialCoeff G (Fp.{u} p)) (rfl : j + m = j + m) (W.w j)
          (wAct W m q ((fromBase (G := G) p B hY q).hom (extendZero hB hC q b))) := by
  obtain ⟨u, rfl⟩ := exists_sum_fromBase hY hG W h
  obtain ⟨κ, hκ⟩ := exists_smul_one_eq_of_connectedSpace (k := ZMod p) (Y := C)
    (groupMap continuous_subtype_val 0 (u 0))
  refine ⟨κ, fun {m q} hq b hb => ?_⟩
  have e₀ : Cech.pairCup (zero_add q) (groupMap continuous_subtype_val 0 (u 0)) b = κ • b := by
    rw [← hκ, LinearMap.map_smul₂]
    exact congrArg _ (one_pairCup _ b)
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single 0]
  · rw [pairCup_wAct_left W (Nat.zero_le j) _ (zero_add m), pairCup_wAct_right W hq _ (zero_add q),
      ← fromBase_pairCup, pairCup_extendZero, e₀, mul_zero, pow_zero, one_smul,
      map_smul, map_smul, map_smul, map_smul, ← wAct_eq W]
  · intro i hi hi0
    rw [pairCup_wAct_left W (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) _ rfl,
      pairCup_wAct_right W hq _ rfl, ← fromBase_pairCup, pairCup_extendZero,
      hb i (Nat.pos_of_ne_zero hi0) _ rfl, map_zero, map_zero, map_zero, smul_zero, map_zero]
  · exact fun h => absurd (Finset.mem_range.2 (Nat.succ_pos j)) h

variable [ContinuousConstSMul G X] [T2Space X] (hA : ∀ g : G, g • A ⊆ A) {n : ℕ}
  (hP : IsPoincareDualityPair (ZMod p) X A n)
  (hT : TotallyNonhomologous (G := G) p (∅ : Set X)) {f : Y → X} (hf : Continuous f)
  (hfe : ∀ (g : G) y, f (g • y) = g • f y) (hAB : B ⊆ f ⁻¹' A)
  (hJ : ∀ m > n, Function.Bijective (pairPull (p := p) hf hfe hAB m))
  (l : ∀ i, PairGroup (ZMod p) X A i →ₗ[ZMod p] HG p G A i)
  (hl : ∀ i x, (toCech (G := G) A (Fp.{u} p) i).hom (l i x) = x)

include hP hT hJ in
omit [T2Space Y] [ParacompactSpace Y] in
/-- **Classes with a coordinate that vanishes**: let `z` be a class of `(X, A)` of degree `m > n`
such that every class of `Y` acts on `f^*z` as a multiple of a class of `BG`. If the coordinate of
`z` in the formal dimension `n` is zero, then `z = 0`. -/
theorem eq_zero_of_coord_eq_zero {m : ℕ} (hm : n < m) {z : HG p G A m}
    (hz : ∀ {j : ℕ} (h : BorelGroup p G Y j), ∃ κ : ZMod p,
      pairCup rfl h (pairPull hf hfe hAB m z) = κ •
        act Set.univ B (trivialCoeff G (Fp.{u} p)) (rfl : j + m = j + m) (W.w j)
          (pairPull hf hfe hAB m z)) (h0 : coord W hG hA l hl n m z = 0) : z = 0 := by
  by_contra hne
  obtain ⟨j, b, hb⟩ := exists_coord_pairCup_ne_zero W hG hA l hl hP hT hne
  obtain ⟨κ, hκ⟩ := hz (pairPull hf hfe (Set.empty_subset _) j b)
  rw [← pairPull_cup, ← pairPull_act, ← map_smul] at hκ
  rw [(hJ _ (by omega)).1 hκ, map_smul, coord_act W hG hA l hl _ hm.le, h0, smul_zero,
    smul_zero] at hb
  exact hb rfl

end Socle

end CechBorel

end TopComb
