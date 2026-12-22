module

public import TopComb.Cohomology.QuaternionGrading

/-!
# The degree-four coefficient specialization

The ring properties used here are the one-dimensional degree-zero group,
periodicity by cup product with the chosen class, and nilpotence of
homogeneous classes in the other three residue classes. Over the field of
two elements the only possible evaluation is the indicator of nonzero
classes in degrees divisible by four.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicTopology TauCeti

namespace TopComb.QuaternionAction.Specialization

open Volovikov.Periodicity (Fp)
open BorelCyclicDegrees (H)
open scoped Classical

variable (G : Type) [Group G] {t : DegreeFour G}

/-- The periodicity and nilpotence hypotheses on the coefficient ring. -/
structure PeriodicRing (t : DegreeFour G) : Prop where
  rank_zero : Module.finrank (ZMod 2) (Coh G 0) = 1
  periodic : ∀ i, Function.Bijective (cup G 4 i (4+i) rfl t)
  nilpotent : ∀ i, ¬4 ∣ i → ∀ x : Coh G i, ∃ v : BorelClass G (ZMod 2),
    BorelClass.Powers ⟨i,x⟩ v ∧ v.2 = 0

theorem unit_ne : (BG G).singularCohomologyZeroOne (k := ZMod 2) ≠ 0 :=
  Volovikov.singularCohomologyZeroOne_ne_zero (F := ZMod 2) (X := BG G) (classifyingSpaceBasepoint G)

private theorem unit_cup {a b : ℕ} (h : 0 + a = b) :
    Function.Injective (cup G 0 a b h (BG G).singularCohomologyZeroOne) := by
  obtain rfl : b = a := by simpa using h.symm
  intro x y he
  exact ((BG G).singularCup_singularCohomologyZeroOne_left h x).symm.trans
    (he.trans ((BG G).singularCup_singularCohomologyZeroOne_left h y))

private theorem injective_composite {a b c : ℕ} (h : a + b = c)
    {x : Coh G a} {y : Coh G b}
    (hx : ∀ i j (e : a + i = j), Function.Injective (cup G a i j e x))
    (hy : ∀ i j (e : b + i = j), Function.Injective (cup G b i j e y)) :
    ∀ i j (e : c + i = j), Function.Injective (cup G c i j e (cup G a b c h x y)) := by
  intro i j e u v he
  have eq (w : Coh G i) : cup G c i j e (cup G a b c h x y) w =
      cup G a (b+i) j (by omega) x (cup G b i (b+i) rfl y w) :=
    (BG G).singularCup_assoc_unit (ZMod 2) h e rfl (by omega) _ _ _
  rw [eq,eq] at he
  exact hy i _ rfl (hx _ j (by omega) he)

/-- Nilpotence rules out injective multiplication. -/
private theorem not_injective_nil {a : ℕ} {x : Coh G a}
    (h : ∃ v : BorelClass G (ZMod 2), BorelClass.Powers ⟨a,x⟩ v ∧ v.2 = 0) :
    ¬ ∀ i j (e : a + i = j), Function.Injective (cup G a i j e x) := by
  intro hi
  obtain ⟨v,hv,hz⟩ := h
  have hh : ∀ i j (e : v.1 + i = j), Function.Injective (cup G v.1 i j e v.2) := by
    clear hz
    induction hv with
    | one => exact fun _ _ h => unit_cup G h
    | self => exact hi
    | mul _ _ _ h _ _ hx hy => exact injective_composite G h hx hy
  exact unit_ne G (hh 0 _ rfl (by rw [hz,map_zero];rfl))

variable (h : PeriodicRing G t)
include h

private theorem rank_multiple {i : ℕ} (hi : 4 ∣ i) : Module.finrank (ZMod 2) (Coh G i) = 1 := by
  obtain ⟨d,rfl⟩ := hi
  induction d with
  | zero => exact h.rank_zero
  | succ d ih =>
    rw [Nat.mul_succ,add_comm,← (LinearEquiv.ofBijective _ (h.periodic (4*d))).finrank_eq,ih]

private theorem unique_nonzero {i : ℕ} (hi : 4 ∣ i) {x y : Coh G i}
    (hx : x ≠ 0) (hy : y ≠ 0) : x = y := by
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hx).mp (rank_multiple G h hi) y
  rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c with rfl | rfl
  · rw [zero_smul] at hc
    exact (hy hc.symm).elim
  · rwa [one_smul] at hc

private theorem multiple_injective {i : ℕ} (hi : 4 ∣ i) {x : Coh G i} (hx : x ≠ 0) :
    ∀ a b (e : i + a = b), Function.Injective (cup G i a b e x) := by
  obtain ⟨d,rfl⟩ := hi
  induction d with
  | zero =>
    rw [unique_nonzero G h (dvd_zero _) hx (unit_ne G)]
    exact fun _ _ e => unit_cup G e
  | succ d ih =>
    generalize hg : 4 * (d+1) = j at x hx ⊢
    rw [Nat.mul_succ,add_comm] at hg
    subst j
    obtain ⟨y,rfl⟩ := (h.periodic (4*d)).2 x
    have hy : y ≠ 0 := fun hz => hx (by rw [hz,map_zero])
    refine injective_composite G rfl ?_ (ih hy)
    intro a b e
    subst b
    exact (h.periodic a).1

private theorem degree_split {a b c : ℕ} (e : a + b = c) {x : Coh G a} {y : Coh G b}
    (hc : 4 ∣ c) (hne : cup G a b c e x y ≠ 0) : 4 ∣ b := by
  by_contra hb
  apply not_injective_nil G (h.nilpotent b hb y)
  intro i j f u v huv
  apply multiple_injective G h hc hne i (a+j) (by omega)
  have eq (w : Coh G i) : cup G c i (a+j) (by omega) (cup G a b c e x y) w =
      cup G a j (a+j) rfl x (cup G b i j f y w) :=
    (BG G).singularCup_assoc_unit (ZMod 2) e (by omega) f rfl _ _ _
  rw [eq,eq,huv]

/-- The coefficient of the period generator, extended by zero in all
degrees not divisible by four. -/
def detector (i : ℕ) : Coh G i →ₗ[ZMod 2] ZMod 2 where
  toFun x := if 4 ∣ i ∧ x ≠ 0 then 1 else 0
  map_add' x y := by
    by_cases hi : 4 ∣ i
    · by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      rw [unique_nonzero G h hi hx hy, ← two_smul (ZMod 2),
        show (2 : ZMod 2) = 0 by decide, zero_smul]
      simp [hi,hy,show (1:ZMod 2)+1=0 by decide]
    · simp [hi]
  map_smul' c x := by
    rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c with rfl | rfl <;> simp

/-- Construction of η from the ring input for III(4.34). -/
def evaluation : Evaluation G t where
  value := detector G h
  unit := ite_eq_left ⟨dvd_zero _,unit_ne G⟩
  period := ite_eq_left ⟨dvd_refl _,fun ht => unit_ne G ((h.periodic 0).1 (by rw [ht,map_zero]; rfl))⟩
  off := by intro a ha x; exact ite_eq_right fun hx => ha hx.1
  mul := by
    intro a b c e x y
    change (if 4 ∣ c ∧ cup G a b c e x y ≠ 0 then (1 : ZMod 2) else 0) =
      (if 4 ∣ a ∧ x ≠ 0 then 1 else 0) * (if 4 ∣ b ∧ y ≠ 0 then 1 else 0)
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    have he : 4 ∣ c ∧ cup G a b c e x y ≠ 0 ↔ 4 ∣ a ∧ 4 ∣ b := by
      constructor
      · rintro ⟨hc,hne⟩
        have hb := degree_split G h e hc hne
        exact ⟨by omega,hb⟩
      · rintro ⟨ha,hb⟩
        exact ⟨by omega,fun hz => hy (multiple_injective G h ha hx _ _ e
          (hz.trans (map_zero _).symm))⟩
    simp only [he]
    by_cases ha : 4 ∣ a <;> by_cases hb : 4 ∣ b <;> simp [ha,hb,hx,hy]

omit h in
/-- A trivial residual action gives a fiber extension by projection. -/
def trivialLift [Finite G] {F : Type} [TopologicalSpace F] [MulAction G F]
    (ht : ∀ (g : G) (x : F), g • x = x)
    (hf : ∀ i, Module.Finite (ZMod 2) (H 2 (TopCat.of F) i)) : FiberLift G F where
  lift i := (TopCat.singularCohomologyMap (R := Fp 2) (k := ZMod 2) (M := Fp 2)
    ((borelTrivialIso ht).hom ≫ snd (BG G) (TopCat.of F)) i).hom
  finite := hf
  section_spec := by
    intro i x
    let pr := (borelTrivialIso ht).hom ≫ snd (BG G) (TopCat.of F)
    have he : TopCat.ofHom (borelFiberIncl G F) ≫ pr = 𝟙 _ := by
      refine TopCat.ext fun y => ?_
      change (borelTrivialHomeomorph ht (borelFiberIncl G F y)).2 = y
      rw [borelFiberIncl_apply,borelTrivialHomeomorph_mk]
    change TopCat.singularCohomologyMap (R := Fp 2) (M := Fp 2) (k := ZMod 2)
      (TopCat.ofHom (borelFiberIncl G F)) i (TopCat.singularCohomologyMap pr i x) = x
    rw [← ConcreteCategory.comp_apply,← TopCat.singularCohomologyMap_comp,he,
      TopCat.singularCohomologyMap_id]
    rfl

end TopComb.QuaternionAction.Specialization
