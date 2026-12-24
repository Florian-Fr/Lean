module

public import TopComb.CechBorel.Squares
public import TopComb.CechBorel.FixedSequence

@[expose] public section

/-!
# Steenrod squares in Čech cohomology and their relation to Čech–Borel cohomology

`Cech.sq A i n m h : Ȟⁿ(X, A; ℤ₂) ⟶ Ȟᵐ(X, A; ℤ₂)`, `i + n = m`, is the Steenrod square in Čech
cohomology, obtained from the square of `CechBorel.sq` for the trivial group.

* `Cech.sq_eq_zero`, `Cech.sq_zero`, `Cech.sq_self`, `Cech.sq_naturality`, `Cech.sq_cup`: the
  standard properties, with the Cartan formula.
* `CechBorel.toCech_sq`: the squares commute with the restriction `Ȟⁿ_G(X, A) → Ȟⁿ(X, A)` to the
  fibre.
* `CechBorel.toFixedSpace_sq`, `CechBorel.fixedRestriction_sq`: they commute with the restriction to
  the fixed set.
* `CechBorel.fromBase_sq`: they commute with `Ȟⁿ(X, A) → Ȟⁿ_G(X, A)` for a trivial action.
* `CechBorel.sq_act`: the Cartan formula for the products with the classes of `H^*(BG; ℤ₂)`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Finset TopComb.Smith

universe u

namespace TopComb.Cech

open TopComb.CechBorel

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The Steenrod square** `Sqⁱ : Ȟⁿ(X, A; ℤ₂) ⟶ Ȟᵐ(X, A; ℤ₂)`, `m = i + n`, in Čech
cohomology. -/
def sq (A : Set X) (i n m : ℕ) (h : i + n = m) :
    cohomology PUnit.{1} X A (fieldCoeff.{0, u} (ZMod 2)) n ⟶
      cohomology PUnit.{1} X A (fieldCoeff.{0, u} (ZMod 2)) m :=
  (trivialGroupIso A (fieldCoeff.{0, u} (ZMod 2)) n).inv ≫ CechBorel.sq Set.univ A i n m h ≫
    (trivialGroupIso A (fieldCoeff.{0, u} (ZMod 2)) m).hom

variable {A : Set X}

/-- The comparison with the Čech–Borel cohomology of the trivial group commutes with the
squares. -/
@[reassoc]
theorem trivialGroupIso_sq (i n m : ℕ) (h : i + n = m) :
    (trivialGroupIso A (fieldCoeff.{0, u} (ZMod 2)) n).hom ≫ sq A i n m h =
      CechBorel.sq Set.univ A i n m h ≫
        (trivialGroupIso A (fieldCoeff.{0, u} (ZMod 2)) m).hom :=
  Iso.hom_inv_id_assoc _ _

theorem trivialGroupIso_sq_apply (i n m : ℕ) (h : i + n = m)
    (x : CechBorel.cohomology (G := PUnit.{1}) A (twoCoeff.{u} PUnit.{1}) n) :
    (trivialGroupIso A (fieldCoeff.{0, u} (ZMod 2)) m).hom.hom
        ((CechBorel.sq Set.univ A i n m h).hom x) =
      (sq A i n m h).hom ((trivialGroupIso A (fieldCoeff.{0, u} (ZMod 2)) n).hom.hom x) :=
  (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (trivialGroupIso_sq i n m h)) x).symm

/-- Every Čech class is the image of a class of the Čech–Borel cohomology of the trivial group. -/
theorem exists_trivialGroupIso_eq {n : ℕ}
    (x : cohomology PUnit.{1} X A (fieldCoeff.{0, u} (ZMod 2)) n) :
    ∃ y, (trivialGroupIso A (fieldCoeff.{0, u} (ZMod 2)) n).hom.hom y = x :=
  ⟨_, LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (trivialGroupIso A (fieldCoeff.{0, u} (ZMod 2)) n).inv_hom_id) x⟩

/-- **`Sqⁱ x = 0` for `i` greater than the degree of `x`.** -/
theorem sq_eq_zero {i n m : ℕ} (h : i + n = m) (hi : n < i) : sq A i n m h = 0 := by
  rw [sq, CechBorel.sq_eq_zero h hi, zero_comp, comp_zero]

/-- **`Sq⁰` is the identity.** -/
theorem sq_zero (n : ℕ) : sq A 0 n n (zero_add n) = 𝟙 _ := by
  rw [sq, CechBorel.sq_zero, Category.id_comp, Iso.inv_hom_id]

/-- **`Sqⁿ x = x ∪ x`** for a class `x` of degree `n`. -/
theorem sq_self {n m : ℕ} (h : n + n = m)
    (x : cohomology PUnit.{1} X A (fieldCoeff.{0, u} (ZMod 2)) n) :
    (sq A n n m h).hom x =
      cup (smulPairing (ZMod 2) (fieldCoeff.{0, u} (ZMod 2)))
        (Set.subset_union_left (s := A) (t := A)) h x x := by
  obtain ⟨y, rfl⟩ := exists_trivialGroupIso_eq x
  rw [← trivialGroupIso_sq_apply, CechBorel.sq_self]
  exact trivialGroupIso_cup _ _ h y y

/-- **The Cartan formula** `Sqᵏ(x ∪ y) = ∑ᵢ Sqⁱ x ∪ Sqᵏ⁻ⁱ y` in Čech cohomology, for the product
`Ȟᵖ(X, A) × Ȟ^q(X, B) → Ȟⁿ(X, C)`, `C ⊆ A ∪ B`. -/
theorem sq_cup {B C : Set X} (hC : C ⊆ A ∪ B) {p q n k m : ℕ} (hn : p + q = n) (hm : k + n = m)
    (x : cohomology PUnit.{1} X A (fieldCoeff.{0, u} (ZMod 2)) p)
    (y : cohomology PUnit.{1} X B (fieldCoeff.{0, u} (ZMod 2)) q) :
    (sq C k n m hm).hom (cup (smulPairing (ZMod 2) (fieldCoeff.{0, u} (ZMod 2))) hC hn x y) =
      ∑ i : Fin (k + 1), cup (smulPairing (ZMod 2) (fieldCoeff.{0, u} (ZMod 2))) hC
        (show (i + p) + ((k - i) + q) = m by omega)
          ((sq A i p (i + p) rfl).hom x) ((sq B (k - i) q (k - i + q) rfl).hom y) := by
  obtain ⟨x, rfl⟩ := exists_trivialGroupIso_eq x
  obtain ⟨y, rfl⟩ := exists_trivialGroupIso_eq y
  have h := CechBorel.sq_cup hC hn hm x y
  have h' := congrArg (trivialGroupIso C (fieldCoeff.{0, u} (ZMod 2)) m).hom.hom h
  rw [trivialGroupIso_sq_apply, map_sum] at h'
  refine (congrArg _ (trivialGroupIso_cup _ hC hn x y).symm).trans (h'.trans ?_)
  refine sum_congr rfl fun i _ => (trivialGroupIso_cup _ hC _ _ _).trans ?_
  rw [trivialGroupIso_sq_apply, trivialGroupIso_sq_apply]
  rfl

/-- **Naturality of the Steenrod squares** in Čech cohomology: `f^* Sqⁱ = Sqⁱ f^*` for a map
`f : (X, A) → (Y, B)`. -/
theorem sq_naturality {f : X → Y} (hf : Continuous f) {B : Set Y} (hAB : A ⊆ f ⁻¹' B) (i n m : ℕ)
    (h : i + n = m) :
    sq B i n m h ≫ cohomologyMap (G := PUnit.{1}) .rel (fieldCoeff.{0, u} (ZMod 2)) m hf
        (fun _ _ => rfl) hAB =
      cohomologyMap (G := PUnit.{1}) .rel (fieldCoeff.{0, u} (ZMod 2)) n hf (fun _ _ => rfl) hAB ≫
        sq A i n m h := by
  rw [← cancel_epi (trivialGroupIso B (fieldCoeff.{0, u} (ZMod 2)) n).hom,
    trivialGroupIso_sq_assoc, ← trivialGroupIso_naturality, ← Category.assoc, ← Category.assoc,
    ← trivialGroupIso_naturality, Category.assoc, Category.assoc, trivialGroupIso_sq,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (CechBorel.sq_naturality hf (α := MonoidHom.id PUnit.{1})
    (fun _ _ => rfl) (Set.subset_univ _) hAB i n m h)

theorem cohomologyMap_sq {f : X → Y} (hf : Continuous f) {B : Set Y} (hAB : A ⊆ f ⁻¹' B)
    (i n m : ℕ) (h : i + n = m) (x : cohomology PUnit.{1} Y B (fieldCoeff.{0, u} (ZMod 2)) n) :
    (cohomologyMap (G := PUnit.{1}) .rel (fieldCoeff.{0, u} (ZMod 2)) m hf (fun _ _ => rfl)
        hAB).hom ((sq B i n m h).hom x) =
      (sq A i n m h).hom ((cohomologyMap (G := PUnit.{1}) .rel (fieldCoeff.{0, u} (ZMod 2)) n hf
        (fun _ _ => rfl) hAB).hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (sq_naturality hf hAB i n m h)) x

end TopComb.Cech

namespace TopComb.CechBorel

variable {G : Type} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X] {A B : Set X}

/-- **The Steenrod squares commute with the restriction to the fibre**
`Ȟⁿ_G(X, A; ℤ₂) → Ȟⁿ(X, A; ℤ₂)`. -/
theorem toCech_sq (i n m : ℕ) (h : i + n = m) :
    sq Set.univ A i n m h ≫ toCech (G := G) A (fieldCoeff.{0, u} (ZMod 2)) m =
      toCech (G := G) A (fieldCoeff.{0, u} (ZMod 2)) n ≫ Cech.sq A i n m h := by
  rw [toCech, toCech, Category.assoc, Cech.trivialGroupIso_sq, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (sq_naturality _ _ _ _ i n m h)

theorem toCech_sq_apply (i n m : ℕ) (h : i + n = m)
    (x : cohomology (G := G) A (twoCoeff.{u} G) n) :
    (toCech (G := G) A (fieldCoeff.{0, u} (ZMod 2)) m).hom ((sq Set.univ A i n m h).hom x) =
      (Cech.sq A i n m h).hom ((toCech (G := G) A (fieldCoeff.{0, u} (ZMod 2)) n).hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (toCech_sq i n m h)) x

/-- **The Steenrod squares commute with the restrictions to the space of fixed points**
`Ȟⁿ_G(C, D; ℤ₂) → Ȟⁿ_G(F, A ∩ F; ℤ₂)`, `F ⊆ C`, `A ∩ F ⊆ D`. -/
theorem toFixedSpace_sq {C D : Set X} (hC : MulAction.fixedPoints G X ⊆ C)
    (hD : A ∩ MulAction.fixedPoints G X ⊆ D) (i n m : ℕ) (h : i + n = m) :
    sq C D i n m h ≫ toFixedSpace A (fieldCoeff.{0, u} (ZMod 2)) m hC hD =
      toFixedSpace A (fieldCoeff.{0, u} (ZMod 2)) n hC hD ≫ sq Set.univ _ i n m h :=
  sq_naturality _ _ _ _ i n m h

/-- **The Steenrod squares commute with the restriction to the fixed set**
`j^* : Ȟⁿ_G(X, A; ℤ₂) → Ȟⁿ_G(F, A ∩ F; ℤ₂)`. -/
theorem fixedRestriction_sq (i n m : ℕ) (h : i + n = m)
    (x : cohomology (G := G) A (twoCoeff.{u} G) n) :
    (fixedRestriction (G := G) A (fieldCoeff.{0, u} (ZMod 2)) m).hom
        ((sq Set.univ A i n m h).hom x) =
      (sq Set.univ _ i n m h).hom
        ((fixedRestriction (G := G) A (fieldCoeff.{0, u} (ZMod 2)) n).hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (toFixedSpace_sq _ _ i n m h)) x

/-- **The Steenrod squares of the classes of the base**: for a trivial action the squares commute
with the map `Ȟⁿ(X, A; ℤ₂) → Ȟⁿ_G(X, A; ℤ₂)`. -/
theorem fromBase_sq (hX : ∀ (g : G) (x : X), g • x = x) (i n m : ℕ)
    (h : i + n = m) :
    Cech.sq A i n m h ≫ fromBase (G := G) 2 A hX m =
      fromBase (G := G) 2 A hX n ≫ sq Set.univ A i n m h := by
  rw [fromBase, fromBase, Cech.sq, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    Category.assoc]
  exact congrArg (_ ≫ ·) (sq_naturality _ _ _ _ i n m h)

theorem fromBase_sq_apply (hX : ∀ (g : G) (x : X), g • x = x) (i n m : ℕ)
    (h : i + n = m) (x : Cech.cohomology PUnit.{1} X A (fieldCoeff.{0, u} (ZMod 2)) n) :
    (fromBase (G := G) 2 A hX m).hom ((Cech.sq A i n m h).hom x) =
      (sq Set.univ A i n m h).hom ((fromBase (G := G) 2 A hX n).hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (fromBase_sq hX i n m h)) x

/-- **The Cartan formula for the products with the classes of `BG`**:
`Sqᵏ(a x) = ∑ᵢ Sqⁱ(a) Sqᵏ⁻ⁱ(x)` for `a ∈ Hᵖ(BG; ℤ₂)` and `x ∈ Ȟ^q_G(A, B; ℤ₂)`. -/
theorem sq_act {p q n k m : ℕ} (hn : p + q = n) (hm : k + n = m)
    (a : classifyingCohomology.{u} G (ZMod 2) p) (x : cohomologyIn A B (twoCoeff.{u} G) q) :
    (sq A B k n m hm).hom (act A B (twoCoeff.{u} G) hn a x) =
      ∑ i : Fin (k + 1), act A B (twoCoeff.{u} G) (show (i + p) + ((k - i) + q) = m by omega)
        ((sq Set.univ ∅ i p (i + p) rfl).hom a) ((sq A B (k - i) q (k - i + q) rfl).hom x) := by
  refine (sq_cup Set.subset_union_right hn hm ((fromPoint A p).hom a) x).trans ?_
  refine sum_congr rfl fun i _ => ?_
  refine congrArg (fun b => cup (scalarPairing (twoCoeff.{u} G)) A Set.subset_union_right _ b _) ?_
  exact (cohomologyInMap_sq (X := X) (Y := PUnit.{u + 1}) (α := MonoidHom.id G) continuous_const
    (fun _ _ => rfl) (Set.subset_univ _) (Set.empty_subset _) i p (i + p) rfl a).symm

end TopComb.CechBorel
