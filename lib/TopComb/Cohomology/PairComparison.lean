module

public import TopComb.Cohomology.PairLocalization

/-!
# Localization commutes with passage to relative cohomology

If a map of pairs over `BG` is a local isomorphism on both ambient spaces
and subspaces then it is one on the pairs. The two diagram chases use a
single denominator at a time and then multiply the denominators, so ordinary
graded cup products suffice. See tom Dieck, *Transformation Groups*, III.(4.36).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology

namespace TopComb.PairLocalization

variable {G : Type} [Group G] {k : Type} [CommRing k] {M : ModuleCat.{0} k}
  {P Q : TopPair.{0}} {S : Set (BorelClass G k)} {n : ℕ}

local notation "𝕜" => (ModuleCat.of k k)
local notation "BG" => TopCat.of (classifyingSpace G)

/-- The kernel and cokernel of the absolute pullback are `S`-torsion. -/
def Local (M : ModuleCat.{0} k) (S : Set (BorelClass G k)) {X Y : TopCat.{0}}
    (p : X ⟶ BG) (f : Y ⟶ X) : Prop :=
  (∀ i (x : H M X i), pull M f i x = 0 → ∃ s ∈ S, act M p s i x = 0) ∧
  ∀ i (y : H M Y i), ∃ s ∈ S, ∃ x, pull M f (s.1 + i) x = act M (f ≫ p) s i y

/-- A property of homogeneous relative classes holds after multiplication by
some denominator. The output degree is explicit for reassociating sums. -/
def After (S : Set (BorelClass G k)) (p : P.fst ⟶ BG) (x : R M P n)
    (T : ∀ i, R M P i → Prop) : Prop :=
  ∃ s ∈ S, ∃ m, ∃ h : s.1 + n = m, T m (cup M P p s h x)

/-- The relative pullback becomes an isomorphism after inverting `S`. -/
def Relative (M : ModuleCat.{0} k) (S : Set (BorelClass G k))
    (p : P.fst ⟶ BG) (f : Q ⟶ P) : Prop :=
  (∀ i (x : R M P i), rel M f i x = 0 → After S p x (fun _ y => y = 0)) ∧
  ∀ i (y : R M Q i), After S (TopPair.Hom.fst f ≫ p) y (fun j z => ∃ x, rel M f j x = z)

/-- Two successive multiplications can be combined into a single denominator. -/
theorem After.step (hS : IsMultiplicative S) {p : P.fst ⟶ BG} {x : R M P n}
    {T : ∀ i, R M P i → Prop} {s : BorelClass G k} (hs : s ∈ S)
    (hy : After S p (cup M P p s rfl x) T) : After S p x T := by
  obtain ⟨t, ht, m, hm, he⟩ := hy
  have ha : (t.1 + s.1) + n = m := by omega
  refine ⟨_, hS.mul_mem t ht s hs _ rfl, m, ha, ?_⟩
  refine Eq.mp (congrArg (T m) ?_) he
  unfold cup pull
  dsimp only
  rw [← TopCat.singularCup_naturality]
  symm
  exact P.singularCup_assoc k (by monoidal) (by monoidal) rfl ha rfl hm _ _ _

variable {p : P.fst ⟶ TopCat.of (classifyingSpace G)} {f : Q ⟶ P}

theorem After.zero (hS : IsMultiplicative S) :
    After S p (0 : R M P n) (fun _ y => y = 0) :=
  ⟨_, hS.one_mem, _, rfl, map_zero _⟩

/-- The subspace calculation for the kernel. -/
theorem delta_kernel (hS : IsMultiplicative S)
    (hX : Local M S p (TopPair.Hom.fst f))
    (hA : Local M S (P.map ≫ p) (TopPair.Hom.snd f))
    (z : H M P.snd n) (hz : rel M f _ (delta M P n z) = 0) :
    After S p (delta M P n z) (fun _ y => y = 0) := by
  rw [rel_delta] at hz
  obtain ⟨b, hb⟩ := lift_restrict hz
  obtain ⟨s, hs, a, ha⟩ := hX.2 n b
  let u := act M (P.map ≫ p) s n z - pull M P.map _ a
  have hu : pull M (TopPair.Hom.snd f) _ u = 0 := by
    unfold u
    rw [map_sub, pull_act, pull_restrict, ← hb, ha, pull_act,
      ← Category.assoc, TopPair.Hom.w, Category.assoc, sub_self]
  obtain ⟨t, ht, htu⟩ := hA.1 _ u hu
  apply After.step hS hs
  refine ⟨t, ht, _, rfl, ?_⟩
  have hd : delta M P _ u = delta M P _ (act M (P.map ≫ p) s n z) := by
    unfold u
    rw [map_sub, delta_restrict, sub_zero]
  change cup M P p t rfl (cup M P p s rfl (delta M P n z)) = 0
  rw [cup_delta, ← hd, map_zsmul, cup_delta p t u, htu, map_zero, smul_zero, smul_zero]

theorem kernel_aux (hS : IsMultiplicative S)
    (hX : Local M S p (TopPair.Hom.fst f))
    (hA : Local M S (P.map ≫ p) (TopPair.Hom.snd f))
    (x : R M P n) (hx : rel M f _ x = 0) (h : forget M P n x = 0) :
    After S p x (fun _ y => y = 0) := by
  cases n with
  | zero => rw [forget_zero_inj h]; exact After.zero hS
  | succ n =>
    obtain ⟨z, rfl⟩ := lift_delta h
    exact delta_kernel hS hX hA z hx


/-- The relative cokernel calculation after the absolute class has been lifted. -/
theorem cokernel_aux (hS : IsMultiplicative S)
    (hA : Local M S (P.map ≫ p) (TopPair.Hom.snd f))
    (y : R M Q n) (x : R M P n) (hx : forget M Q n (y - rel M f n x) = 0) :
    After S (TopPair.Hom.fst f ≫ p) y (fun j z => ∃ w, rel M f j w = z) := by
  cases n with
  | zero =>
    have he := sub_eq_zero.mp (forget_zero_inj hx)
    refine ⟨_, hS.one_mem, _, rfl, cup M P p _ rfl x, ?_⟩
    rw [rel_cup, ← he]
  | succ n =>
    obtain ⟨z, hz⟩ := lift_delta hx
    obtain ⟨s, hs, a, ha⟩ := hA.2 n z
    have ha' : pull M (TopPair.Hom.snd f) _ a =
        act M (Q.map ≫ TopPair.Hom.fst f ≫ p) s n z := by
      rw [← Category.assoc, TopPair.Hom.w, Category.assoc] at ha
      exact ha
    refine ⟨s, hs, _, rfl, ((-1 : ℤ) ^ s.1) • delta M P _ a + cup M P p s rfl x, ?_⟩
    have hr : rel M f (s.1 + (n + 1)) (delta M P (s.1 + n) a) =
        delta M Q _ (pull M (TopPair.Hom.snd f) _ a) := rel_delta f a
    rw [map_add, map_zsmul, hr, rel_cup, ha', ← cup_delta _ s z, hz, map_sub, sub_add_cancel]

/-- Relative comparison for any map of pairs over `BG`, with arbitrary module
coefficients. Both the kernel and cokernel are killed element by element. -/
theorem comparison (hS : IsMultiplicative S)
    (hX : Local M S p (TopPair.Hom.fst f))
    (hA : Local M S (P.map ≫ p) (TopPair.Hom.snd f)) : Relative M S p f := by
  constructor
  · intro i x hx
    obtain ⟨s, hs, h⟩ := hX.1 _ (forget M P _ x) (by rw [pull_forget, hx, map_zero])
    apply After.step hS hs
    apply kernel_aux hS hX hA
    · rw [rel_cup, hx, map_zero]
    · rw [forget_cup, h]
  · intro i y
    obtain ⟨s, hs, a, ha⟩ := hX.2 _ (forget M Q _ y)
    obtain ⟨t, ht, hb⟩ := hA.1 _ (pull M P.map _ a) (by
      rw [pull_restrict, ha, pull_act, restrict_forget, map_zero])
    obtain ⟨x, hx⟩ := lift_forget (P := P) (x := act M p t _ a) (by rw [pull_act, hb])
    apply After.step hS hs
    apply After.step hS ht
    apply cokernel_aux hS hA _ x
    rw [map_sub, ← pull_forget, hx, pull_act, ha, forget_cup, forget_cup, sub_self]

end TopComb.PairLocalization
