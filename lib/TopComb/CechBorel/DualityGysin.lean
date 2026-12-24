module

public import TopComb.CechBorel.DualityPairs
public import TopComb.CechBorel.ProjectiveEquivariantRing
public import TopComb.CechBorel.Localization

/-!
# Products and the Gysin sequences

Let `G` be a group of prime order `p` that acts on a space `X`, and let `A ⊆ X` be invariant. The
groups `Ȟ_G^*(X, A; ℤ_p)` and `Ȟ_G^*(X, A; I)`, for the kernel `I` of the sum `(G → ℤ_p) → ℤ_p`, are
modules over the ring `Ȟ_G^*(X; ℤ_p)` (`CechBorel.pairCup`, `CechBorel.kernelCup`). All maps of the
two Gysin sequences are linear over this ring, up to sign for the connecting maps:

* `CechBorel.toCech_pairCup`: `i^*(b x) = i^*(b) i^*(x)`;
* `CechBorel.kernelToCech_kernelCup`, `CechBorel.diffToKernel_pairCup`;
* `CechBorel.toKernelConnecting_pairCup`, `CechBorel.fromKernelConnecting_kernelCup`.

The composite `Ȟ^*(X, A; ℤ_p) → Ȟ_G^*(X, A; I) → Ȟ^*(X, A; ℤ_p)` is nilpotent
(`CechBorel.iterate_kernelToCech_diffToKernel`), since it is induced by `g − 1` on `G → ℤ_p` and
`(g − 1)ᵖ = gᵖ − 1 = 0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] {A : Set X}

/-- **The product** `Ȟⁱ_G(X; ℤ_p) × Ȟʲ_G(X, A; ℤ_p) → Ȟⁿ_G(X, A; ℤ_p)`, `i + j = n`. -/
abbrev pairCup {i j n : ℕ} (h : i + j = n) :
    BorelGroup p G X i →ₗ[ZMod p] HG p G A j →ₗ[ZMod p] HG p G A n :=
  cup (scalarPairing (trivialCoeff G (Fp.{u} p))) Set.univ Set.subset_union_right h

theorem pairCup_assoc {a b c m m' n : ℕ} (h₁₂ : a + b = m) (h : m + c = n)
    (h₂₃ : b + c = m') (h' : a + m' = n) (x : BorelGroup p G X a) (y : BorelGroup p G X b)
    (z : HG p G A c) :
    pairCup h (borelCup h₁₂ x y) z = pairCup h' x (pairCup h₂₃ y z) :=
  cup_assoc _ _ _ _ (fun (a b c : Fp.{u} p) => mul_smul a.down b.down c)
    _ _ _ _ _ _ _ _ _ _ _

theorem borelOne_pairCup {b : ℕ} (h : 0 + b = b) (x : HG p G A b) :
    pairCup h borelOne x = x :=
  one_cup _ _ _ (fun a => one_smul _ a) _ _

/-- **Graded commutativity** of the product of `Ȟ_G^*(X; ℤ_p)`. -/
theorem borelCup_comm {a b n : ℕ} (h : a + b = n) (h' : b + a = n) (x : BorelGroup p G X a)
    (y : BorelGroup p G X b) :
    borelCup h x y = (-1 : ZMod p) ^ (a * b) • borelCup h' y x :=
  cup_comm _ _ (fun (a b : ULift (ZMod p)) => ULift.down_injective (mul_comm b.down a.down))
    _ _ h h' x y

/-- The action of `H^*(BG; ℤ_p)` passes to the first factor of a product. -/
theorem act_pairCup {a b c m m' n : ℕ} (h₁₂ : a + b = m) (h : m + c = n) (h₂₃ : b + c = m')
    (h' : a + m' = n) (w : HBG.{u} p G a) (x : BorelGroup p G X b) (z : HG p G A c) :
    pairCup h (act Set.univ ∅ (trivialCoeff G (Fp.{u} p)) h₁₂ w x) z =
      act Set.univ A (trivialCoeff G (Fp.{u} p)) h' w (pairCup h₂₃ x z) :=
  act_cup _ _ h₁₂ h h₂₃ h' w x z

/-- The action of `H^*(BG; ℤ_p)` passes to the second factor of a product, up to sign. -/
theorem pairCup_act {a b c m m' n : ℕ} (h₁₂ : a + c = m) (h : b + m = n) (h₂₃ : b + c = m')
    (h' : a + m' = n) (w : HBG.{u} p G a) (x : BorelGroup p G X b) (z : HG p G A c) :
    pairCup h x (act Set.univ A (trivialCoeff G (Fp.{u} p)) h₁₂ w z) =
      (-1 : ZMod p) ^ (a * b) •
        act Set.univ A (trivialCoeff G (Fp.{u} p)) h' w (pairCup h₂₃ x z) := by
  have e := pairCup_assoc (A := A) rfl (by omega) h₂₃ h'
    ((fromPoint (X := X) Set.univ a).hom w) x z
  have e' := pairCup_assoc (A := A) (add_comm b a) (by omega) h₁₂ h x
    ((fromPoint (X := X) Set.univ a).hom w) z
  refine e'.symm.trans (Eq.trans ?_ (congrArg _ e))
  rw [borelCup_comm (add_comm b a) rfl, map_smul, LinearMap.smul_apply, mul_comm]

section Maps

variable [Finite G]

variable (p) in
/-- **The product** `Ȟⁱ_G(X; ℤ_p) × Ȟʲ_G(X, A; I) → Ȟⁿ_G(X, A; I)`, `i + j = n`. -/
abbrev kernelCup {i j n : ℕ} (h : i + j = n) :
    BorelGroup p G X i →ₗ[ZMod p] HK p G A j →ₗ[ZMod p] HK p G A n :=
  cup (scalarPairing (sumKernel.{u} p G)) Set.univ Set.subset_union_right h

/-- **The connecting map to the coefficients `I` is linear** up to sign. -/
theorem toKernelConnecting_pairCup (hA : ∀ g : G, g • A ⊆ A) {i j n : ℕ} (h : i + j = n)
    (h' : i + (j + 1) = n + 1) (b : BorelGroup p G X i) (z : HG p G A j) :
    (toKernelConnecting p A hA n).hom (pairCup h b z) =
      (-1 : ZMod p) ^ i • kernelCup p h' b ((toKernelConnecting p A hA j).hom z) :=
  coeffCohomologyConnecting_cup (coeffExact_sum.{u} p G) (coeffExact_sum.{u} p G)
    (scalarPairing _) (scalarPairing _) (scalarPairing _)
    (fun (a : Fp.{u} p) m => map_smul (kernelIncl.{u} p G).toLinearMap a.down m)
    (fun (a : Fp.{u} p) m => map_smul (sumCoeff.{u} p G).toLinearMap a.down m)
    (fun _ => Set.subset_univ _) hA h h' b z

/-- **The connecting map from the coefficients `I` is linear** up to sign. -/
theorem fromKernelConnecting_kernelCup (hA : ∀ g : G, g • A ⊆ A) {g : G}
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) {i j n : ℕ} (h : i + j = n)
    (h' : i + (j + 1) = n + 1) (b : BorelGroup p G X i) (z : HK p G A j) :
    (fromKernelConnecting (p := p) A hA hg n).hom (kernelCup p h b z) =
      (-1 : ZMod p) ^ i • pairCup h' b ((fromKernelConnecting (p := p) A hA hg j).hom z) :=
  coeffCohomologyConnecting_cup (coeffExact_const.{u} hg) (coeffExact_const.{u} hg)
    (scalarPairing _) (scalarPairing _) (scalarPairing _)
    (fun (a : Fp.{u} p) m => map_smul (constCoeff G (Fp.{u} p)).toLinearMap a.down m)
    (fun (a : Fp.{u} p) m => map_smul (diffCoeff.{u} (p := p) hg).toLinearMap a.down m)
    (fun _ => Set.subset_univ _) hA h h' b z

end Maps

/-- **Maps of coefficients are linear** over `Ȟ_G^*(X; ℤ_p)`. -/
theorem coeffCohomologyMap_scalarCup {M N : ModuleCat.{u} (ZMod p)}
    {ρ : Representation (ZMod p) G M} {σ : Representation (ZMod p) G N}
    (φ : CoeffHom (MonoidHom.id G) ρ σ) {i j n : ℕ} (h : i + j = n) (b : BorelGroup p G X i)
    (z : cohomology (G := G) A ρ j) :
    (coeffCohomologyMap Set.univ A φ n).hom
        (cup (scalarPairing ρ) Set.univ Set.subset_union_right h b z) =
      cup (scalarPairing σ) Set.univ Set.subset_union_right h b
        ((coeffCohomologyMap Set.univ A φ j).hom z) := by
  have e := cohomologyInMap_cup (α := MonoidHom.id G) (A := Set.univ) (A' := Set.univ)
    (B₃ := A) (B₃' := A) continuous_id (fun _ _ => rfl) (scalarPairing σ) (scalarPairing ρ)
    Set.subset_union_right Set.subset_union_right (subset_refl _) (subset_refl (∅ : Set X))
    (subset_refl A) (subset_refl A) (CoeffHom.id _) φ φ
    (fun (a : Fp.{u} p) b => map_smul φ.toLinearMap a.down b) h b z
  rw [cohomologyInMap_id, cohomologyInMap_eq_coeffCohomologyMap,
    cohomologyInMap_eq_coeffCohomologyMap] at e
  exact e

/-- **The restriction to the fibre is multiplicative**: `i^*(b z) = i^*(b) i^*(z)`. -/
theorem toCech_pairCup {i j n : ℕ} (h : i + j = n) (b : BorelGroup p G X i) (z : HG p G A j) :
    (toCech (G := G) A (Fp.{u} p) n).hom (pairCup h b z) =
      Cech.pairCup h ((toCech (G := G) (∅ : Set X) (Fp.{u} p) i).hom b)
        ((toCech (G := G) A (Fp.{u} p) j).hom z) := by
  refine (congrArg (trivialGroupIso A (Fp.{u} p) n).hom.hom
    (cohomologyInMap_cup (α := (1 : PUnit.{1} →* G)) continuous_id
      (fun _ x => (one_smul G x).symm :
        ∀ (g : PUnit.{1}) (x : X), id (g • x) = (1 : PUnit.{1} →* G) g • id x)
      (scalarPairing (trivialCoeff PUnit.{1} (Fp.{u} p))) _
      Set.subset_union_right _ _ subset_rfl subset_rfl _ (CoeffHom.ofTrivial _ LinearMap.id)
      (CoeffHom.ofTrivial _ LinearMap.id) (CoeffHom.ofTrivial _ LinearMap.id)
      (fun _ _ => rfl) h b z)).trans ?_
  exact trivialGroupIso_cup _ _ h _ _

section Shapiro

variable [Finite G] [ContinuousConstSMul G X] [T2Space X]

/-- **Shapiro's isomorphism is multiplicative**: the class `b` of `Ȟ_G^*(X; ℤ_p)` acts on
`Ȟ^*(X, A; ℤ_p)` by the product with `i^*(b)`. -/
theorem shapiroIso_cup (hA : ∀ g : G, g • A ⊆ A) {i j n : ℕ} (h : i + j = n)
    (b : BorelGroup p G X i) (z : cohomology (G := G) A (coinduced G (Fp.{u} p)) j) :
    (shapiroIso A hA (Fp.{u} p) n).hom.hom
        (cup (scalarPairing (coinduced G (Fp.{u} p))) Set.univ Set.subset_union_right h b z) =
      Cech.pairCup h ((toCech (G := G) (∅ : Set X) (Fp.{u} p) i).hom b)
        ((shapiroIso A hA (Fp.{u} p) j).hom.hom z) := by
  refine (congrArg (trivialGroupIso A (Fp.{u} p) n).hom.hom
    (cohomologyInMap_cup (α := (1 : PUnit.{1} →* G)) continuous_id
      (fun _ x => (one_smul G x).symm :
        ∀ (g : PUnit.{1}) (x : X), id (g • x) = (1 : PUnit.{1} →* G) g • id x)
      (scalarPairing (trivialCoeff PUnit.{1} (Fp.{u} p))) _
      Set.subset_union_right _ _ subset_rfl subset_rfl _ (CoeffHom.ofTrivial _ LinearMap.id)
      (evalOne G (Fp.{u} p) PUnit.{1}) (evalOne G (Fp.{u} p) PUnit.{1})
      (fun _ _ => rfl) h b z)).trans ?_
  exact trivialGroupIso_cup _ _ h _ _

/-- **The map `Ȟ_G^*(X, A; I) → Ȟ^*(X, A; ℤ_p)` is linear.** -/
theorem kernelToCech_kernelCup (hA : ∀ g : G, g • A ⊆ A) {i j n : ℕ} (h : i + j = n)
    (b : BorelGroup p G X i) (z : HK p G A j) :
    (kernelToCech p A hA n).hom (kernelCup p h b z) =
      Cech.pairCup h ((toCech (G := G) (∅ : Set X) (Fp.{u} p) i).hom b)
        ((kernelToCech p A hA j).hom z) :=
  (congrArg _ (coeffCohomologyMap_scalarCup (kernelIncl.{u} p G) h b z)).trans
    (shapiroIso_cup hA h b _)

/-- **The map `Ȟ^*(X, A; ℤ_p) → Ȟ_G^*(X, A; I)` is linear.** -/
theorem diffToKernel_pairCup (hA : ∀ g : G, g • A ⊆ A) {g : G}
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) {i j n : ℕ} (h : i + j = n) (b : BorelGroup p G X i)
    (a : PairGroup (ZMod p) X A j) :
    (diffToKernel (p := p) A hA hg n).hom
        (Cech.pairCup h ((toCech (G := G) (∅ : Set X) (Fp.{u} p) i).hom b) a) =
      kernelCup p h b ((diffToKernel (p := p) A hA hg j).hom a) := by
  have e : ∀ {m : ℕ} (x : PairGroup (ZMod p) X A m), (shapiroIso A hA (Fp.{u} p) m).hom.hom
      ((shapiroIso A hA (Fp.{u} p) m).inv.hom x) = x := fun {m} x =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (shapiroIso A hA (Fp.{u} p) m).inv_hom_id) x
  have e' : ∀ {m : ℕ} x, (shapiroIso A hA (Fp.{u} p) m).inv.hom
      ((shapiroIso A hA (Fp.{u} p) m).hom.hom x) = x := fun {m} x =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (shapiroIso A hA (Fp.{u} p) m).hom_inv_id) x
  refine Eq.trans ?_ (coeffCohomologyMap_scalarCup (diffCoeff.{u} (p := p) hg) h b _)
  refine congrArg (coeffCohomologyMap Set.univ A (diffCoeff.{u} (p := p) hg) n).hom ?_
  refine Eq.trans ?_ (e' _)
  exact congrArg _ ((shapiroIso_cup hA h b _).trans (congrArg _ (e a))).symm

omit [Finite G] [ContinuousConstSMul G X] [T2Space X] in
/-- A map of coefficients that is zero induces zero. -/
theorem coeffCohomologyMap_eq_zero {M N : ModuleCat.{u} (ZMod p)}
    {ρ : Representation (ZMod p) G M} {σ : Representation (ZMod p) G N}
    (φ : CoeffHom (MonoidHom.id G) ρ σ) (hφ : φ.toLinearMap = 0) {A B : Set X} (n : ℕ)
    (x : cohomologyIn A B ρ n) : (coeffCohomologyMap A B φ n).hom x = 0 := by
  obtain ⟨𝒰, y, rfl⟩ := exists_toCohomologyIn_eq x
  obtain ⟨c, rfl⟩ := exists_cocycleClass y
  rw [← cohomologyInMap_eq_coeffCohomologyMap]
  refine (cohomologyInMap_toCohomologyIn continuous_id (fun _ _ => rfl) (isBorelProjection_id 𝒰)
    subset_rfl subset_rfl φ n _).trans ?_
  refine (congrArg _ ((tupleCohomologyMap_cocycleClass _ _ _ _ _ _ _ n c).trans ?_)).trans
    (map_zero _)
  refine (congrArg _ (Subtype.ext (Subtype.ext (funext fun w => ?_)))).trans (map_zero _)
  exact LinearMap.congr_fun hφ _

/-- The map `φ ↦ gφ − φ` of `G → ℤ_p` as a map of representations, and its powers. -/
def diffPow {g : G} (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (m : ℕ) :
    CoeffHom (MonoidHom.id G) (coinduced G (Fp.{u} p)) (coinduced G (Fp.{u} p)) :=
  ⟨(coinduced G (Fp.{u} p) g - 1) ^ m, fun h φ => by
    have hc : Commute (coinduced G (Fp.{u} p) g) (coinduced G (Fp.{u} p) h) :=
      ((map_mul _ _ _).symm.trans (congrArg _ (mul_comm_of_generator hg h))).trans (map_mul _ _ _)
    exact LinearMap.congr_fun ((hc.sub_left (Commute.one_left _)).pow_left m).eq φ⟩

omit [Finite G] in
/-- The `p`-th power of `φ ↦ gφ − φ` is zero. -/
theorem diffPow_prime (hG : Nat.card G = p) {g : G} (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    (diffPow.{u} (p := p) hg p).toLinearMap = 0 := by
  have e : ((Polynomial.X - 1 : Polynomial (ZMod p)) ^ p) = Polynomial.X ^ p - 1 := by
    rw [sub_pow_char, one_pow]
  have e' := congrArg (Polynomial.aeval (R := ZMod p) (coinduced G (Fp.{u} p) g)) e
  have hg' : g ^ p = 1 := (congrArg (g ^ ·) hG).symm.trans pow_card_eq_one'
  rw [map_pow, map_sub, map_sub, map_pow, map_one, Polynomial.aeval_X, ← map_pow, hg', map_one,
    sub_self] at e'
  exact e'

/-- **The composite `Ȟ^*(X, A; ℤ_p) → Ȟ_G^*(X, A; I) → Ȟ^*(X, A; ℤ_p)` is nilpotent**: its `p`-th
power is zero. -/
theorem iterate_kernelToCech_diffToKernel (hG : Nat.card G = p) (hA : ∀ g : G, g • A ⊆ A) {g : G}
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (n : ℕ) (a : PairGroup (ZMod p) X A n) :
    (fun a => (kernelToCech p A hA n).hom ((diffToKernel (p := p) A hA hg n).hom a))^[p] a = 0 := by
  let S := shapiroIso A hA (Fp.{u} p) n
  have e : ∀ x, S.inv.hom (S.hom.hom x) = x := fun x =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom S.hom_inv_id) x
  have e₁ : ∀ x, (kernelToCech p A hA n).hom ((diffToKernel (p := p) A hA hg n).hom x) =
      S.hom.hom ((coeffCohomologyMap Set.univ A (diffPow.{u} (p := p) hg 1) n).hom
        (S.inv.hom x)) := fun x =>
    congrArg S.hom.hom (coeffCohomologyMap_comp_apply (diffCoeff.{u} (p := p) hg)
      (kernelIncl.{u} p G) (diffPow.{u} (p := p) hg 1) (pow_one _) n _)
  have h : ∀ m, (fun a => (kernelToCech p A hA n).hom
      ((diffToKernel (p := p) A hA hg n).hom a))^[m + 1] a = S.hom.hom
        ((coeffCohomologyMap Set.univ A (diffPow.{u} (p := p) hg (m + 1)) n).hom
          (S.inv.hom a)) := by
    intro m
    induction m with
    | zero => exact e₁ a
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, e₁, e]
      exact congrArg _ (coeffCohomologyMap_comp_apply (diffPow.{u} (p := p) hg (m + 1))
        (diffPow.{u} (p := p) hg 1) (diffPow.{u} (p := p) hg (m + 1 + 1))
        ((pow_succ' _ _).trans (congrArg (· * _) (pow_one _).symm)) n _)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
  have h' : (diffPow.{u} (p := p) hg (m + 1)).toLinearMap = 0 :=
    (congrArg (fun k => (diffPow.{u} (p := p) hg k).toLinearMap) hm.symm).trans
      (diffPow_prime hG hg)
  refine (congrArg (fun k => (fun a => (kernelToCech p A hA n).hom
    ((diffToKernel (p := p) A hA hg n).hom a))^[k] a) hm).trans ((h m).trans ?_)
  rw [coeffCohomologyMap_eq_zero _ h', map_zero]

end Shapiro

end TopComb.CechBorel
