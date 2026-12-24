module

public import TopComb.CechBorel.SquaresTupleCartan
public import TopComb.CechBorel.TrivialGroup

@[expose] public section

/-!
# Steenrod squares in Čech–Borel cohomology

For a `G`-space `X` and subsets `A`, `B` the Steenrod squares
`CechBorel.sq A B i n m h : Ȟⁿ_G(A, B; ℤ₂) ⟶ Ȟᵐ_G(A, B; ℤ₂)`, `i + n = m`, are the colimits of the
squares in the cohomology of the Borel nerves. The case `A = X` is the cohomology of the pair of
Borel constructions `(X ×_G EG, B ×_G EG)`.

* `CechBorel.sq_eq_zero`, `CechBorel.sq_zero`, `CechBorel.sq_self`: `Sqⁱ x = 0` for `i` greater
  than the degree, `Sq⁰ x = x`, `Sqⁿ x = x ∪ x` for `x` of degree `n`.
* `CechBorel.sq_naturality`: naturality along `f : X → Y` equivariant along `α : G₁ → G₂`; this
  contains the restriction to subspaces, to the fibre (`α` the inclusion of the trivial group) and
  to the fixed set.
* `CechBorel.sq_connecting`: the squares commute with the connecting maps.
* `CechBorel.sq_cup`: the Cartan formula.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Finset TopComb.Smith TopComb.Cech Pointwise

namespace TopComb.CechBorel

universe u

section Square

variable {G : Type} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X] (A B : Set X)

variable (G) in
/-- The squares on the diagram of the cohomology of the Borel nerves. -/
def sqDiagram (i n m : ℕ) (h : i + n = m) :
    cohomologyInDiagram A B (twoCoeff.{u} G) n ⟶ cohomologyInDiagram A B (twoCoeff.{u} G) m where
  app 𝒰 := tupleSq (borelNerve 𝒰 A) (borelNerve 𝒰 B) i n m h
  naturality _ _ g :=
    (tupleSq_naturality (MonoidHom.id G) _
      (isBorelProjection_projection (leOfHom g)).map_borelVertex_smul
      ((isBorelProjection_projection (leOfHom g)).carries subset_rfl)
      ((isBorelProjection_projection (leOfHom g)).carries subset_rfl)
      (CoeffHom.id (twoCoeff.{u} G)).map_smul' i n m h).symm

/-- **The Steenrod square** `Sqⁱ : Ȟⁿ_G(A, B; ℤ₂) ⟶ Ȟᵐ_G(A, B; ℤ₂)`, `m = i + n`, in
Čech–Borel cohomology. -/
def sq (i n m : ℕ) (h : i + n = m) :
    cohomologyIn A B (twoCoeff.{u} G) n ⟶ cohomologyIn A B (twoCoeff.{u} G) m :=
  colimMap (sqDiagram G A B i n m h)

variable {A B}

/-- The square of a class of a covering. -/
@[reassoc]
theorem toCohomologyIn_sq (i n m : ℕ) (h : i + n = m) (𝒰 : GCovering G X) :
    toCohomologyIn A B (twoCoeff.{u} G) n 𝒰 ≫ sq A B i n m h =
      tupleSq (borelNerve 𝒰 A) (borelNerve 𝒰 B) i n m h ≫
        toCohomologyIn A B (twoCoeff.{u} G) m 𝒰 :=
  ι_colimMap _ _

theorem sq_toCohomologyIn (i n m : ℕ) (h : i + n = m) (𝒰 : GCovering G X)
    (x : nerveCohomology 𝒰 A B (twoCoeff.{u} G) n) :
    (sq A B i n m h).hom ((toCohomologyIn A B (twoCoeff.{u} G) n 𝒰).hom x) =
      (toCohomologyIn A B (twoCoeff.{u} G) m 𝒰).hom
        ((tupleSq (borelNerve 𝒰 A) (borelNerve 𝒰 B) i n m h).hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (toCohomologyIn_sq i n m h 𝒰)) x

/-- **`Sqⁱ x = 0` for `i` greater than the degree of `x`.** -/
theorem sq_eq_zero {i n m : ℕ} (h : i + n = m) (hi : n < i) : sq (G := G) A B i n m h = 0 :=
  cohomologyIn_hom_ext fun 𝒰 => by
    rw [toCohomologyIn_sq, tupleSq_eq_zero h hi, zero_comp, comp_zero]

/-- **`Sq⁰` is the identity.** -/
theorem sq_zero (n : ℕ) : sq (G := G) A B 0 n n (zero_add n) = 𝟙 _ :=
  cohomologyIn_hom_ext fun 𝒰 => by
    rw [toCohomologyIn_sq, tupleSq_zero, Category.id_comp, Category.comp_id]

/-- **`Sqⁿ x = x ∪ x`** for a class `x` of degree `n`. -/
theorem sq_self {n m : ℕ} (h : n + n = m) (x : cohomologyIn A B (twoCoeff.{u} G) n) :
    (sq A B n n m h).hom x =
      cup (scalarPairing (twoCoeff.{u} G)) A (Set.subset_union_left (s := B) (t := B)) h x x := by
  obtain ⟨𝒰, x, rfl⟩ := exists_toCohomologyIn_eq x
  rw [sq_toCohomologyIn, cup_toCohomologyIn, tupleSq_self]
  rfl

/-- **The Cartan formula** `Sqᵏ(x ∪ y) = ∑ᵢ Sqⁱ x ∪ Sqᵏ⁻ⁱ y` in Čech–Borel cohomology, for the
product `Ȟᵖ_G(A, B₁) × Ȟ^q_G(A, B₂) → Ȟⁿ_G(A, B₃)`, `B₃ ⊆ B₁ ∪ B₂`. -/
theorem sq_cup {B₁ B₂ B₃ : Set X} (hB : B₃ ⊆ B₁ ∪ B₂) {p q n k m : ℕ} (hn : p + q = n)
    (hm : k + n = m) (x : cohomologyIn A B₁ (twoCoeff.{u} G) p)
    (y : cohomologyIn A B₂ (twoCoeff.{u} G) q) :
    (sq A B₃ k n m hm).hom (cup (scalarPairing (twoCoeff.{u} G)) A hB hn x y) =
      ∑ i : Fin (k + 1), cup (scalarPairing (twoCoeff.{u} G)) A hB
        (show (i + p) + ((k - i) + q) = m by omega)
          ((sq A B₁ i p (i + p) rfl).hom x) ((sq A B₂ (k - i) q (k - i + q) rfl).hom y) := by
  obtain ⟨𝒰, x, y, rfl, rfl⟩ := exists_toCohomologyIn_eq₂ x y
  rw [cup_toCohomologyIn, sq_toCohomologyIn, nerveCup, tupleSq_cup _ hn hm, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sq_toCohomologyIn, sq_toCohomologyIn, cup_toCohomologyIn]
  rfl

end Square

section Naturality

variable {G₁ G₂ : Type} [Group G₁] [Group G₂] {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G₁ X] [MulAction G₂ Y] {α : G₁ →* G₂} {f : X → Y}
  {A B : Set X} {A' B' : Set Y}

/-- **Naturality of the Steenrod squares**: `f^* Sqⁱ = Sqⁱ f^*` for a map `f : (X; A, B) →
(Y; A', B')` equivariant along `α : G₁ → G₂`. -/
@[reassoc]
theorem sq_naturality (hf : Continuous f) (hfe : ∀ g x, f (g • x) = α g • f x) (hA : A ⊆ f ⁻¹' A')
    (hB : B ⊆ f ⁻¹' B') (i n m : ℕ) (h : i + n = m) :
    sq A' B' i n m h ≫ cohomologyInMap α hf hfe hA hB
        (CoeffHom.ofTrivial α (LinearMap.id (M := fieldCoeff.{0, u} (ZMod 2)))) m =
      cohomologyInMap α hf hfe hA hB
        (CoeffHom.ofTrivial α (LinearMap.id (M := fieldCoeff.{0, u} (ZMod 2)))) n ≫
          sq A B i n m h := by
  refine cohomologyIn_hom_ext fun 𝒰 => ?_
  obtain ⟨p, hp⟩ := exists_isBorelProjection_comapAlong hf hfe 𝒰
  rw [toCohomologyIn_sq_assoc, toCohomologyIn_cohomologyInMap hf hfe hp,
    toCohomologyIn_cohomologyInMap_assoc hf hfe hp, toCohomologyIn_sq, ← Category.assoc,
    ← Category.assoc]
  exact congrArg (· ≫ _) (tupleSq_naturality α _ hp.map_borelVertex_smul (hp.carries hA)
    (hp.carries hB) _ i n m h)

theorem cohomologyInMap_sq (hf : Continuous f) (hfe : ∀ g x, f (g • x) = α g • f x)
    (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') (i n m : ℕ) (h : i + n = m)
    (x : cohomologyIn A' B' (twoCoeff.{u} G₂) n) :
    (cohomologyInMap α hf hfe hA hB (CoeffHom.ofTrivial α LinearMap.id) m).hom
        ((sq A' B' i n m h).hom x) =
      (sq A B i n m h).hom
        ((cohomologyInMap α hf hfe hA hB (CoeffHom.ofTrivial α LinearMap.id) n).hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (sq_naturality hf hfe hA hB i n m h)) x

end Naturality

section Connecting

variable {G : Type} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X] {A B C : Set X}

/-- **Stability**: the Steenrod squares commute with the connecting map
`Ȟⁿ_G(B, C; ℤ₂) → Ȟⁿ⁺¹_G(A, B; ℤ₂)`. -/
theorem sq_connecting (hBA : B ⊆ A) (hCB : C ⊆ B) (hB : ∀ g : G, g • B ⊆ B) (i n m : ℕ)
    (h : i + n = m) (h' : i + (n + 1) = m + 1) :
    sq B C i n m h ≫ cohomologyInConnecting (twoCoeff.{u} G) hBA hCB hB m =
      cohomologyInConnecting (twoCoeff.{u} G) hBA hCB hB n ≫ sq A B i (n + 1) (m + 1) h' := by
  refine cohomologyIn_hom_ext fun 𝒰 => ?_
  rw [toCohomologyIn_sq_assoc, toCohomologyIn_connecting, toCohomologyIn_connecting_assoc,
    toCohomologyIn_sq, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (tupleSq_connecting (borelNerve_mono 𝒰 hBA) (borelNerve_mono 𝒰 hCB)
    (fun g => spans_borelNerve_smul hB g) i n m h h')

end Connecting

end TopComb.CechBorel
