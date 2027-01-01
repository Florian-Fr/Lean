module

public import TopComb.RipsOperations.Retraction
public import TopComb.RipsOperations.Round
public import TopComb.RipsOperations.Square

/-!
# The degree-one square along Rips transitions

Every small positive transition kills the image on a wedge of round spheres.
On round real projective space the image survives all positive transitions
through `2π/3`. The statements concern the actual singular cohomology operation,
including the structure maps in the opposite category.
-/

@[expose] public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex Metric TauCeti Real
open TopComb.OperationStability TopComb.Persistence
open scoped Classical

namespace TopComb.RipsOperations

variable {X Y W : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace W] {s t : ℝ} {n : ℕ}

theorem pull_apply {A B C : TopCat.{0}} (d : ℕ) (f : A ⟶ B) (g : B ⟶ C)
    (a : H F₂ d C) : pull F₂ d (f ≫ g) a = pull F₂ d f (pull F₂ d g a) :=
  ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp f g d) a

theorem square_homeo_sphere (e : X ≃ₜ TopCat.sphere.{0} n) (a : H F₂ 1 (TopCat.of X)) :
    square _ a = 0 := by
  let i : TopCat.of X ≅ TopCat.sphere.{0} n := TopCat.isoOfHomeo e
  have h : pull F₂ 1 i.hom (pull F₂ 1 i.inv a) = a := by
    rw [← pull_apply, Iso.hom_inv_id]
    exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id _ _) a
  rw [← h, square_pull, square_sphere, map_zero]

/-- Vanishing of the pulled-back squares at a pair of scales. -/
def Kills (X : Type) [MetricSpace X] (h : s ≤ t) : Prop :=
  ∀ a : H F₂ 1 ((openRips X).obj t), pull F₂ 2 ((openRips X).map (homOfLE h))
    (square _ a) = 0

theorem Round.kills (S : Round X n) (hs : 0 < s) (hst : s < t) (ha : s < π / 2) :
    Kills X hst.le := by
  obtain ⟨f, g, h⟩ := S.factor hst hs ha
  let a₁ : (openRips X).obj s ⟶ TopCat.of X := TopCat.ofHom f
  let a₂ : TopCat.of X ⟶ (openRips X).obj t := TopCat.ofHom g
  have he := pull_homotopic F₂ 2 (f := (openRips X).map (homOfLE hst.le))
    (g := a₁ ≫ a₂) h
  intro a
  rw [he, pull_apply, ← square_pull,
    square_homeo_sphere (n := n) (S.coord.trans Homeomorph.ulift.symm), map_zero]

theorem Kills.map {h : s ≤ t} (hX : Kills X h) (f : X → Y) (hf : Short f)
    (a : H F₂ 1 ((openRips Y).obj t)) :
    pull F₂ 2 (lift f hf (le_refl s))
      (pull F₂ 2 ((openRips Y).map (homOfLE h)) (square _ a)) = 0 := by
  have he : lift f hf (le_refl s) ≫ (openRips Y).map (homOfLE h) =
      (openRips X).map (homOfLE h) ≫ lift f hf (le_refl t) :=
    (lift_comp hf short_id hf rfl (le_refl s) h).trans
      (lift_comp short_id hf hf rfl h (le_refl t)).symm
  rw [← pull_apply, he, pull_apply, ← square_pull]
  exact hX _

theorem Wedge.kills {x : X} {y : Y} (G : Wedge x y W) {h : s ≤ t}
    (hX : Kills X h) (hY : Kills Y h) : Kills W h := by
  intro a
  apply G.joint F₂ 2 s
  · rw [map_zero, hX.map G.left G.short_left]
  · rw [map_zero, hY.map G.right G.short_right]

/-- An iterated metric wedge of the round spheres of dimensions one through `n`.
All choices of attaching points are allowed. -/
inductive Bouquet : ℕ → (X : Type) → [MetricSpace X] → Prop where
  | circle {X : Type} [MetricSpace X] (S : Round X 1) : Bouquet 1 X
  | attach {m : ℕ} {X Y W : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace W]
      {x : X} {y : Y} (B : Bouquet m X) (S : Round Y (m+1)) (G : Wedge x y W) :
      Bouquet (m+1) W

theorem Bouquet.kills (B : Bouquet n X) (hs : 0 < s) (hst : s < t) (ha : s < π / 2) :
    Kills X hst.le := by
  induction B with
  | circle S => exact S.kills hs hst ha
  | attach _ S G ih => exact G.kills ih (S.kills hs hst ha)

theorem Projective.survives (P : Projective X n) (hn : 2 ≤ n) (hs : 0 < s)
    (hst : s ≤ t) (ht : t ≤ 2 * π / 3) : ¬ Kills X hst := by
  obtain ⟨a, ha⟩ := square_projective hn
  obtain ⟨f, g, h⟩ := P.retract ht hs hst
  let A := TopCat.of (RealProjectiveSpace n)
  let a₁ : A ⟶ (openRips X).obj s := TopCat.ofHom f
  let a₂ : (openRips X).obj t ⟶ A := TopCat.ofHom g
  have he := pull_homotopic F₂ 2 (f := 𝟙 A)
    (g := a₁ ≫ (openRips X).map (homOfLE hst) ≫ a₂) h
  intro hz
  unfold Kills at hz
  apply ha
  have e := (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id A 2)
    (square _ a)).symm
  exact e.trans <| by
    change pull F₂ 2 (𝟙 A) (square _ a) = 0
    rw [he, pull_apply, pull_apply, ← square_pull, hz, map_zero]

/-- The image module of the first square on a Rips filtration. -/
abbrev squareImage (X : Type) [MetricSpace X] := openRips X ⋙ sqOne.image

theorem kills_iff (X : Type) [MetricSpace X] (h : s ≤ t) :
    Kills X h ↔ (squareImage X).map (homOfLE h) = 0 := by
  let A := (openRips X).obj s
  let B := (openRips X).obj t
  let f := (openRips X).map (homOfLE h)
  have he : sqOne.extend B = ModuleCat.ofHom (square B) :=
    sqOne.extend_eq (cellular_realization (K X t))
  constructor
  · intro hz
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    change pull F₂ 2 f u.val = 0
    obtain ⟨v, hv⟩ := (show ∃ v, sqOne.extend B v = u.val from u.property)
    rw [← hv, he]
    exact hz v
  · intro heq a
    let u : LinearMap.range (sqOne.extend B).hom := ⟨square B a, ⟨a, by rw [he]; rfl⟩⟩
    have hh := congrArg Quiver.Hom.unop heq
    exact congrArg Subtype.val (ConcreteCategory.congr_hom hh u)

end TopComb.RipsOperations
