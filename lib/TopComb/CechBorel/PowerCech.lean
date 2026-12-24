module

public import TopComb.CechBorel.PowerOperations
public import TopComb.CechBorel.Lifts

/-!
# Reduced powers in Čech cohomology and the restriction maps

Let `p` be an odd prime. The Čech cohomology of `(X, A)` is the Čech–Borel cohomology for the
trivial group. In this way the reduced powers `Pⁱ : Ȟⁿ(X, A; ℤ_p) → Ȟᵐ(X, A; ℤ_p)`,
`m = n + 2 i (p - 1)`, `n` even, are defined (`Cech.reducedPower`), with the properties of the
reduced powers of Čech–Borel cohomology.

For a group `G` acting on `X` the reduced powers commute with the restriction to the fibre
`Ȟⁿ_G(X, A; ℤ_p) → Ȟⁿ(X, A; ℤ_p)` (`CechBorel.toCech_reducedPower`) and, for a trivial action, with
the map `Ȟⁿ(X, A; ℤ_p) → Ȟⁿ_G(X, A; ℤ_p)` (`CechBorel.fromBase_reducedPower`).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Finset TopComb.Smith

universe u

namespace TopComb.Cech

open TopComb.CechBorel

variable {p : ℕ} [Fact p.Prime] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The reduced power** `Pⁱ : Ȟⁿ(X, A; ℤ_p) ⟶ Ȟᵐ(X, A; ℤ_p)`, `m = n + 2 i (p - 1)`, in Čech
cohomology, for `n` even and `p` odd. -/
def reducedPower (A : Set X) (i n m : ℕ) (h : n + 2 * i * (p - 1) = m) :
    cohomology PUnit.{1} X A (Fp.{u} p) n ⟶ cohomology PUnit.{1} X A (Fp.{u} p) m :=
  (trivialGroupIso A (Fp.{u} p) n).inv ≫ CechBorel.reducedPower Set.univ A i n m h ≫
    (trivialGroupIso A (Fp.{u} p) m).hom

variable {A : Set X}

/-- The comparison with the Čech–Borel cohomology of the trivial group commutes with the reduced
powers. -/
@[reassoc]
theorem trivialGroupIso_reducedPower (i n m : ℕ) (h : n + 2 * i * (p - 1) = m) :
    (trivialGroupIso A (Fp.{u} p) n).hom ≫ reducedPower A i n m h =
      CechBorel.reducedPower Set.univ A i n m h ≫ (trivialGroupIso A (Fp.{u} p) m).hom :=
  Iso.hom_inv_id_assoc _ _

theorem trivialGroupIso_reducedPower_apply (i n m : ℕ) (h : n + 2 * i * (p - 1) = m)
    (x : CechBorel.cohomology (G := PUnit.{1}) A (trivialCoeff PUnit.{1} (Fp.{u} p)) n) :
    (trivialGroupIso A (Fp.{u} p) m).hom.hom
        ((CechBorel.reducedPower Set.univ A i n m h).hom x) =
      (reducedPower A i n m h).hom ((trivialGroupIso A (Fp.{u} p) n).hom.hom x) :=
  (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (trivialGroupIso_reducedPower i n m h)) x).symm

omit [Fact p.Prime] in
/-- Every class with coefficients `ℤ_p` is the image of a class of the Čech–Borel cohomology of the
trivial group. -/
theorem exists_trivialGroupIso_eq_prime {n : ℕ} (x : cohomology PUnit.{1} X A (Fp.{u} p) n) :
    ∃ y, (trivialGroupIso A (Fp.{u} p) n).hom.hom y = x :=
  ⟨_, LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (trivialGroupIso A (Fp.{u} p) n).inv_hom_id) x⟩

/-- **`P⁰` is the identity** on classes of even degree. -/
theorem reducedPower_zero (hp : p ≠ 2) {n : ℕ} (hn : Even n) (h : n + 2 * 0 * (p - 1) = n)
    (x : cohomology PUnit.{1} X A (Fp.{u} p) n) : (reducedPower A 0 n n h).hom x = x := by
  obtain ⟨y, rfl⟩ := exists_trivialGroupIso_eq_prime x
  rw [← trivialGroupIso_reducedPower_apply, CechBorel.reducedPower_zero hp hn]

/-- **`Pⁱ x = 0`** for `x` of degree `n < 2 i`. -/
theorem reducedPower_eq_zero {i n m : ℕ} (h : n + 2 * i * (p - 1) = m) (hi : n < 2 * i) :
    reducedPower (p := p) A i n m h = 0 := by
  rw [reducedPower, CechBorel.reducedPower_eq_zero h hi, zero_comp, comp_zero]

/-- **The Cartan formula** `Pˢ(x ∪ y) = ∑ᵢ Pⁱ x ∪ Pˢ⁻ⁱ y` in Čech cohomology, for classes
`x ∈ Ȟᵏ(X, A; ℤ_p)` and `y ∈ Ȟˡ(X, B; ℤ_p)` of even degrees and `C ⊆ A ∪ B`. -/
theorem reducedPower_cup (hp : p ≠ 2) {B C : Set X} (hC : C ⊆ A ∪ B) {k l n s m : ℕ}
    (h : k + l = n) (hm : n + 2 * s * (p - 1) = m) (hk : Even k) (hl : Even l)
    (hd : ∀ i : Fin (s + 1), (k + 2 * i * (p - 1)) + (l + 2 * (s - i) * (p - 1)) = m)
    (x : cohomology PUnit.{1} X A (Fp.{u} p) k) (y : cohomology PUnit.{1} X B (Fp.{u} p) l) :
    (reducedPower C s n m hm).hom (cup (smulPairing (ZMod p) (Fp.{u} p)) hC h x y) =
      ∑ i : Fin (s + 1), cup (smulPairing (ZMod p) (Fp.{u} p)) hC (hd i)
        ((reducedPower A i k _ rfl).hom x) ((reducedPower B (s - i) l _ rfl).hom y) := by
  obtain ⟨x, rfl⟩ := exists_trivialGroupIso_eq_prime x
  obtain ⟨y, rfl⟩ := exists_trivialGroupIso_eq_prime y
  have e := congrArg (trivialGroupIso C (Fp.{u} p) m).hom.hom
    (CechBorel.reducedPower_cup hp hC h hm hk hl hd x y)
  rw [trivialGroupIso_reducedPower_apply, map_sum] at e
  refine (congrArg _ (trivialGroupIso_cup _ hC h x y).symm).trans (e.trans ?_)
  refine sum_congr rfl fun i _ => (trivialGroupIso_cup _ hC _ _ _).trans ?_
  rw [trivialGroupIso_reducedPower_apply, trivialGroupIso_reducedPower_apply]
  rfl

/-- **Naturality of the reduced powers** in Čech cohomology: `f^* Pⁱ = Pⁱ f^*` for a map
`f : (X, A) → (Y, B)`. -/
theorem reducedPower_naturality {f : X → Y} (hf : Continuous f) {B : Set Y} (hAB : A ⊆ f ⁻¹' B)
    (i n m : ℕ) (h : n + 2 * i * (p - 1) = m) :
    reducedPower B i n m h ≫ cohomologyMap (G := PUnit.{1}) .rel (Fp.{u} p) m hf
        (fun _ _ => rfl) hAB =
      cohomologyMap (G := PUnit.{1}) .rel (Fp.{u} p) n hf (fun _ _ => rfl) hAB ≫
        reducedPower A i n m h := by
  rw [← cancel_epi (trivialGroupIso B (Fp.{u} p) n).hom,
    trivialGroupIso_reducedPower_assoc, ← trivialGroupIso_naturality, ← Category.assoc,
    ← Category.assoc, ← trivialGroupIso_naturality, Category.assoc, Category.assoc,
    trivialGroupIso_reducedPower, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (CechBorel.reducedPower_naturality hf (α := MonoidHom.id PUnit.{1})
    (fun _ _ => rfl) (Set.subset_univ _) hAB h)

theorem cohomologyMap_reducedPower {f : X → Y} (hf : Continuous f) {B : Set Y} (hAB : A ⊆ f ⁻¹' B)
    (i n m : ℕ) (h : n + 2 * i * (p - 1) = m) (x : cohomology PUnit.{1} Y B (Fp.{u} p) n) :
    (cohomologyMap (G := PUnit.{1}) .rel (Fp.{u} p) m hf (fun _ _ => rfl)
        hAB).hom ((reducedPower B i n m h).hom x) =
      (reducedPower A i n m h).hom ((cohomologyMap (G := PUnit.{1}) .rel (Fp.{u} p) n hf
        (fun _ _ => rfl) hAB).hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (reducedPower_naturality hf hAB i n m h)) x

end TopComb.Cech

namespace TopComb.CechBorel

variable {p : ℕ} [Fact p.Prime] {G : Type} {X : Type u} [Group G] [MulAction G X]
  [TopologicalSpace X] {A : Set X}

/-- **The reduced powers commute with the restriction to the fibre**
`Ȟⁿ_G(X, A; ℤ_p) → Ȟⁿ(X, A; ℤ_p)`. -/
theorem toCech_reducedPower (i n m : ℕ) (h : n + 2 * i * (p - 1) = m) (x : HG p G A n) :
    (toCech (G := G) A (Fp.{u} p) m).hom ((reducedPower Set.univ A i n m h).hom x) =
      (Cech.reducedPower A i n m h).hom ((toCech (G := G) A (Fp.{u} p) n).hom x) := by
  refine LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (?_ :
    reducedPower Set.univ A i n m h ≫ toCech (G := G) A (Fp.{u} p) m =
      toCech (G := G) A (Fp.{u} p) n ≫ Cech.reducedPower A i n m h)) x
  rw [toCech, toCech, Category.assoc, Cech.trivialGroupIso_reducedPower, ← Category.assoc,
    ← Category.assoc]
  exact congrArg (· ≫ _) (reducedPower_naturality _ _ _ _ h)

/-- **The reduced powers of the classes of the base**: for a trivial action the reduced powers
commute with the map `Ȟⁿ(X, A; ℤ_p) → Ȟⁿ_G(X, A; ℤ_p)`. -/
theorem fromBase_reducedPower (hX : ∀ (g : G) (x : X), g • x = x) (i n m : ℕ)
    (h : n + 2 * i * (p - 1) = m) (x : Cech.cohomology PUnit.{1} X A (Fp.{u} p) n) :
    (fromBase (G := G) p A hX m).hom ((Cech.reducedPower A i n m h).hom x) =
      (reducedPower Set.univ A i n m h).hom ((fromBase (G := G) p A hX n).hom x) := by
  refine LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (?_ :
    Cech.reducedPower A i n m h ≫ fromBase (G := G) p A hX m =
      fromBase (G := G) p A hX n ≫ reducedPower Set.univ A i n m h)) x
  rw [fromBase, fromBase, Cech.reducedPower, Category.assoc, Category.assoc,
    Iso.hom_inv_id_assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (reducedPower_naturality _ _ _ _ h)

end TopComb.CechBorel
