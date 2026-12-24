module

public import TopComb.CechBorel.ProjectiveEquivariantRing

/-!
# Setting `t = 1` in the Čech–Borel cohomology of a trivial action

Let `G` have order `p`. The groups `Hⁿ(BG; ℤ_p)` have generators `w₀ = 1, w₁ = s, w₂ = t, …`,
`w_{2r} = tʳ`, `w_{2r+1} = s tʳ`, with `w_a w_b = w_{a+b}` unless `p`, `a` and `b` are odd, and
`w_a w_b = 0` in that case (`TopComb.CechBorel.exists_classifying_generators`).

For a space `F` with trivial action every class of `Ȟ_G^*(F; ℤ_p) = H^*(BG; ℤ_p) ⊗ Ȟ^*(F; ℤ_p)` is
a sum of products `w_a · x`, `x ∈ Ȟ^*(F; ℤ_p)`, and `TopComb.CechBorel.dehomogenize` is the linear
map to `Ȟ^*(F; ℤ_p)` with `w_a · x ↦ x`. It is multiplicative on the sums of the products `w_a · x`
with `a` even or `p = 2` (`TopComb.CechBorel.dehomogenize_mul`). This is the substitution `t = 1`
in the proof of Theorem VII.3.1 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 379.
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum TopComb.Smith

universe u

namespace TopComb.CechBorel

section Classifying

variable (p : ℕ) [Fact p.Prime] {G : Type} [Group G]

/-- **Generators of `H^*(BG; ℤ_p)`** (Bredon, *Introduction to Compact Transformation Groups*,
p. 370) for a group `G` of order `p`: classes `w_a ≠ 0` of degree `a` with `w₀ = 1` and
`w_a w_b = w_{a+b}` if `p = 2` or `a` or `b` is even, and `w_a w_b = 0` if `p`, `a`, `b` are
odd. -/
theorem exists_classifying_generators (hG : Nat.card G = p) :
    ∃ w : ∀ n, HBG.{u} p G n, (∀ n, w n ≠ 0) ∧ w 0 = classifyingOne.{u} G (ZMod p) ∧
      (∀ {a b n : ℕ} (h : a + b = n), p = 2 ∨ Even a ∨ Even b →
        classifyingCup G (ZMod p) h (w a) (w b) = w n) ∧
      ∀ {a b n : ℕ} (h : a + b = n), p ≠ 2 → Odd a → Odd b →
        classifyingCup G (ZMod p) h (w a) (w b) = 0 := by
  have := finite_of_card hG
  have : IsCyclic G := isCyclic_of_prime_card hG
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  let s := sOne.{u} p hG g hg
  let t := tTwo.{u} p hG g hg
  let w : ∀ n, HBG.{u} p G n := fun n => Nat.twoStepInduction
    (motive := fun n => HBG.{u} p G n) (classifyingOne.{u} G (ZMod p)) s
    (fun n x _ => classifyingCup G (ZMod p) (Nat.add_comm 2 n) t x) n
  have w0 : w 0 = classifyingOne.{u} G (ZMod p) := rfl
  have w1 : w 1 = s := rfl
  have w2 : ∀ {n m : ℕ} (h : 2 + n = m), w m = classifyingCup G (ZMod p) h t (w n) := by
    rintro n _ rfl
    have : ∀ m (h : 2 + n = m) (h' : m = n + 2), w m = classifyingCup G (ZMod p) h t (w n) := by
      rintro _ h rfl
      rfl
    exact this _ rfl (Nat.add_comm 2 n)
  have hne : ∀ n, w n ≠ 0 := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => exact classifyingOne_ne_zero (p := p)
    | one => exact sOne_ne_zero (p := p) hG g hg
    | more n h _ =>
      rw [w2 (Nat.add_comm 2 n)]
      exact fun h' => h ((bijective_tTwo p hG g hg n).1 (h'.trans (map_zero _).symm))
  have one_l : ∀ {n : ℕ} (h : 0 + n = n) (x : HBG.{u} p G n),
      classifyingCup G (ZMod p) h (w 0) x = x := fun h x => borelCup_one_left h x
  -- `s ∪ w_b`
  have hs : ∀ b n (h : 1 + b = n), (p = 2 ∨ Even b → classifyingCup G (ZMod p) h s (w b) = w n) ∧
      (p ≠ 2 → Odd b → classifyingCup G (ZMod p) h s (w b) = 0) := by
    intro b
    induction b using Nat.twoStepInduction with
    | zero =>
      rintro _ rfl
      exact ⟨fun _ => borelCup_one_right (X := PUnit.{u + 1}) rfl s,
        fun _ h => absurd h (by decide)⟩
    | one =>
      rintro _ rfl
      refine ⟨fun h => ?_, fun h _ => sOne_sq_odd p hG g hg h⟩
      refine (sOne_sq_two p hG g hg (h.resolve_right (by decide))).trans ?_
      exact (borelCup_one_right (X := PUnit.{u + 1}) rfl t).symm
    | more b ih _ =>
      rintro n h
      have e : classifyingCup G (ZMod p) h s (w (b + 2)) =
          classifyingCup G (ZMod p) (show 2 + (1 + b) = n by omega) t
            (classifyingCup G (ZMod p) rfl s (w b)) := by
        rw [w2 (Nat.add_comm 2 b), classifyingCup_assoc (Nat.add_comm 2 b) h (m := 3) rfl
          (by omega), classifyingCup_assoc (s := 1 + b) rfl (by omega) (m := 3) rfl (by omega)]
        refine congrArg (fun c => classifyingCup G (ZMod p) _ c (w b)) ?_
        refine (classifyingCup_comm rfl (by omega) s t).trans ?_
        rw [show ((-1 : ZMod p) ^ (1 * 2)) = 1 from by norm_num, one_smul]
      rw [e]
      refine ⟨fun h' => ?_, fun h' h'' => ?_⟩
      · rw [(ih _ rfl).1 (h'.imp_right fun h => by simpa [Nat.even_add] using h),
          ← w2 (show 2 + (1 + b) = n by omega)]
      · rw [(ih _ rfl).2 h' (by simpa [Nat.odd_add] using h''), map_zero]
  have hmul : ∀ a b n (h : a + b = n),
      (p = 2 ∨ Even a ∨ Even b → classifyingCup G (ZMod p) h (w a) (w b) = w n) ∧
      (p ≠ 2 → Odd a → Odd b → classifyingCup G (ZMod p) h (w a) (w b) = 0) := by
    intro a
    induction a using Nat.twoStepInduction with
    | zero =>
      intro b n h
      obtain rfl : b = n := by omega
      exact ⟨fun _ => one_l h _, fun _ h => absurd h (by decide)⟩
    | one =>
      exact fun b n h => ⟨fun h' => (hs b n h).1 (h'.imp_right (Or.resolve_left · (by decide))),
        fun h' _ h'' => (hs b n h).2 h' h''⟩
    | more a ih _ =>
      intro b n h
      have e : classifyingCup G (ZMod p) h (w (a + 2)) (w b) =
          classifyingCup G (ZMod p) (show 2 + (a + b) = n by omega) t
            (classifyingCup G (ZMod p) rfl (w a) (w b)) := by
        rw [w2 (Nat.add_comm 2 a), classifyingCup_assoc rfl _ (Nat.add_comm 2 a) h]
      rw [e]
      refine ⟨fun h' => ?_, fun h' h₁ h₂ => ?_⟩
      · rw [(ih b _ rfl).1 (h'.imp_right (Or.imp_left fun h => by simpa [Nat.even_add] using h)),
          ← w2 (show 2 + (a + b) = n by omega)]
      · rw [(ih b _ rfl).2 h' (by simpa [Nat.odd_add] using h₁) h₂, map_zero]
  exact ⟨w, hne, w0, fun h => (hmul _ _ _ h).1, fun h => (hmul _ _ _ h).2⟩

variable (G) in
/-- A choice of the generators `w_a` of `Hᵃ(BG; ℤ_p)` in `exists_classifying_generators`. -/
structure ClassifyingGenerators where
  /-- The class `w_a`. -/
  w : ∀ n, HBG.{u} p G n
  ne_zero : ∀ n, w n ≠ 0
  w_zero : w 0 = classifyingOne.{u} G (ZMod p)
  mul : ∀ {a b n : ℕ} (h : a + b = n), p = 2 ∨ Even a ∨ Even b →
    classifyingCup G (ZMod p) h (w a) (w b) = w n
  mul_odd : ∀ {a b n : ℕ} (h : a + b = n), p ≠ 2 → Odd a → Odd b →
    classifyingCup G (ZMod p) h (w a) (w b) = 0

/-- **Generators of `H^*(BG; ℤ_p)`** exist for a group `G` of prime order `p`. -/
theorem nonempty_classifyingGenerators (hG : Nat.card G = p) :
    Nonempty (ClassifyingGenerators.{u} p G) := by
  obtain ⟨w, h₁, h₂, h₃, h₄⟩ := exists_classifying_generators.{u} p hG
  exact ⟨⟨w, h₁, h₂, h₃, h₄⟩⟩

end Classifying

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (W : ClassifyingGenerators.{u} p G)

section Classes

variable (X : Type u) [TopologicalSpace X] [MulAction G X]

/-- The image of the class `w_a` in the ring `Ȟ_G^*(X; ℤ_p)`. -/
def ClassifyingGenerators.pull (a : ℕ) : BorelRing p G X :=
  DirectSum.of (BorelGroup p G X) a ((fromPoint Set.univ a).hom (W.w a))

variable {X}

/-- The action of `w_a` is the multiplication with its image. -/
theorem of_act {a b n : ℕ} (h : a + b = n) (x : BorelGroup p G X b) :
    DirectSum.of (BorelGroup p G X) n
      (act Set.univ (∅ : Set X) (trivialCoeff G (Fp.{u} p)) h (W.w a) x) =
        W.pull X a * DirectSum.of (BorelGroup p G X) b x :=
  (borelOf_mul_of_eq h _ x).symm

/-- The generator of degree `0` pulls back to `1`. -/
theorem pull_zero : W.pull X 0 = 1 :=
  congrArg (DirectSum.of (BorelGroup p G X) 0)
    ((congrArg (fromPoint Set.univ 0).hom W.w_zero).trans (fromPoint_one _))

/-- `w_a w_b = w_{a+b}` in `Ȟ_G^*(X; ℤ_p)` if `p = 2` or one of `a`, `b` is even. -/
theorem pull_mul {a b : ℕ} (h : p = 2 ∨ Even a ∨ Even b) :
    W.pull X a * W.pull X b = W.pull X (a + b) :=
  (borelOf_mul_of_eq rfl _ _).trans (congrArg _ ((fromPoint_cup Set.univ rfl _ _).symm.trans
    (congrArg _ (W.mul rfl h))))

/-- `w_a w_b = 0` in `Ȟ_G^*(X; ℤ_p)` if `p`, `a` and `b` are odd. -/
theorem pull_mul_odd {a b : ℕ} (hp : p ≠ 2) (ha : Odd a) (hb : Odd b) :
    W.pull X a * W.pull X b = 0 :=
  (borelOf_mul_of_eq rfl _ _).trans ((congrArg _ ((fromPoint_cup Set.univ rfl _ _).symm.trans
    (congrArg _ (W.mul_odd rfl hp ha hb)))).trans (by rw [map_zero, map_zero]))

/-- `w_a` commutes with all classes of `Ȟ_G^*(X; ℤ_p)` if `p = 2` or `a` is even. -/
theorem pull_comm {a : ℕ} (h : p = 2 ∨ Even a) (z : BorelRing p G X) :
    W.pull X a * z = z * W.pull X a := by
  induction z using DirectSum.induction_on with
  | zero => rw [mul_zero, zero_mul]
  | of b x => exact borelOf_mul_comm (h.imp_right Or.inl) _ _
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]

/-- The classes `w_a` correspond under equivariant maps. -/
theorem borelRingMap_pull {Y : Type u} [TopologicalSpace Y] [MulAction G Y] {f : X → Y}
    (hf : Continuous f) (hfe : ∀ (g : G) x, f (g • x) = g • f x) (a : ℕ) :
    borelRingMap hf hfe (W.pull Y a) = W.pull X a := by
  refine (borelRingMap_of hf hfe a _).trans (congrArg (DirectSum.of (BorelGroup p G X) a) ?_)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyInMap_comp (α := MonoidHom.id G) (β := MonoidHom.id G) (f := f)
      (f' := fun _ : Y => PUnit.unit.{u + 1}) hf hfe continuous_const (fun _ _ => rfl)
      continuous_const (fun _ _ => rfl) (Set.subset_univ _) (Set.empty_subset _)
      (Set.subset_univ _) (Set.empty_subset _) (Set.subset_univ _) (Set.empty_subset _)
      (CoeffHom.id (trivialCoeff G (Fp.{u} p))) (CoeffHom.id _) a).symm) (W.w a)

end Classes

section Trivial

variable {F : Type u} [TopologicalSpace F] [T2Space F] [MulAction G F] (hG : Nat.card G = p)
  (hF : ∀ (g : G) (x : F), g • x = x)

/-- The products `w_{n−i} · xᵢ` form an isomorphism
`⨁_{i ≤ n} Ȟⁱ(F, A; ℤ_p) ≅ Ȟⁿ_G(F, A; ℤ_p)`. -/
def trivialEquiv (A : Set F) (n : ℕ) :
    (∀ i : Fin (n + 1), Cech.cohomology PUnit.{1} F A (Fp.{u} p) i) ≃ₗ[ZMod p] HG p G A n :=
  LinearEquiv.ofBijective
    (∑ i : Fin (n + 1), act Set.univ A (trivialCoeff G (Fp.{u} p))
      (Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2)) (W.w (n - i)) ∘ₗ
        (fromBase p A hF i).hom ∘ₗ LinearMap.proj i)
    ((congrArg Function.Bijective (funext fun x => by
      rw [LinearMap.sum_apply]; rfl)).mp
        (bijective_trivialAction p A hG hF W.w W.ne_zero n))

/-- The isomorphism `⨁ᵢ Ȟⁱ(F, A; ℤ_p) ≅ Ȟ_Gⁿ(F, A; ℤ_p)` for the trivial action takes `(xᵢ)` to `∑ᵢ
w_{n-i} xᵢ`. -/
theorem trivialEquiv_apply (A : Set F) (n : ℕ)
    (x : ∀ i : Fin (n + 1), Cech.cohomology PUnit.{1} F A (Fp.{u} p) i) :
    trivialEquiv W hG hF A n x = ∑ i : Fin (n + 1),
      act Set.univ A (trivialCoeff G (Fp.{u} p))
        (Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2)) (W.w (n - i))
          ((fromBase p A hF i).hom (x i)) := by
  rw [trivialEquiv, LinearEquiv.ofBijective_apply, LinearMap.sum_apply]
  rfl

/-- The formula `∑ᵢ w_{n-i} xᵢ` for the isomorphism of the trivial action, in the ring `Ȟ_G^*(F;
ℤ_p)`. -/
theorem of_trivialEquiv (n : ℕ) (x : ∀ i : Fin (n + 1), Cech.CohomologyGroup (ZMod p) F i) :
    DirectSum.of (BorelGroup p G F) n (trivialEquiv W hG hF ∅ n x) =
      ∑ i : Fin (n + 1), W.pull F (n - i) * baseRingMap hF
        (DirectSum.of (Cech.CohomologyGroup (ZMod p) F) i (x i)) := by
  rw [trivialEquiv_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => (of_act W _ _).trans
    (congrArg _ (baseRingMap_of hF _ _).symm)

/-- The map `w_{n−i} · x ↦ x` in degree `n`. -/
def dehomogenizeAux (n : ℕ) : BorelGroup p G F n →ₗ[ZMod p] Cech.CohomologyRing (ZMod p) F :=
  (∑ i : Fin (n + 1), DirectSum.lof (ZMod p) ℕ (Cech.CohomologyGroup (ZMod p) F) i ∘ₗ
    LinearMap.proj i) ∘ₗ (trivialEquiv W hG hF ∅ n).symm.toLinearMap

/-- **Setting `t = 1`**: the linear map `Ȟ_G^*(F; ℤ_p) → Ȟ^*(F; ℤ_p)`, `w_a · x ↦ x`, for a space
`F` with trivial action. -/
def dehomogenize : BorelRing p G F →ₗ[ZMod p] Cech.CohomologyRing (ZMod p) F :=
  DirectSum.toModule (ZMod p) ℕ _ (dehomogenizeAux W hG hF)

/-- Dehomogenization takes `∑ᵢ w_{n-i} xᵢ` to `∑ᵢ xᵢ`. -/
theorem dehomogenize_of_trivialEquiv (n : ℕ)
    (x : ∀ i : Fin (n + 1), Cech.CohomologyGroup (ZMod p) F i) :
    dehomogenize W hG hF (DirectSum.of (BorelGroup p G F) n (trivialEquiv W hG hF ∅ n x)) =
      ∑ i : Fin (n + 1), DirectSum.of (Cech.CohomologyGroup (ZMod p) F) i (x i) := by
  refine (DirectSum.toModule_lof (ZMod p) n _).trans ?_
  rw [dehomogenizeAux, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.sum_apply]
  rfl

/-- Setting `t = 1` is injective in every degree. -/
theorem injective_dehomogenize_of (n : ℕ) : Function.Injective fun z : BorelGroup p G F n =>
    dehomogenize W hG hF (DirectSum.of (BorelGroup p G F) n z) := by
  intro z z' h
  obtain ⟨x, rfl⟩ := (trivialEquiv W hG hF ∅ n).surjective z
  obtain ⟨x', rfl⟩ := (trivialEquiv W hG hF ∅ n).surjective z'
  refine congrArg _ (funext fun i => ?_)
  have h1 := congrArg (fun c : Cech.CohomologyRing (ZMod p) F => c i)
    ((dehomogenize_of_trivialEquiv W hG hF n x).symm.trans
      (h.trans (dehomogenize_of_trivialEquiv W hG hF n x')))
  have key : ∀ y : ∀ i : Fin (n + 1), Cech.CohomologyGroup (ZMod p) F i,
      (∑ j : Fin (n + 1), DirectSum.of (Cech.CohomologyGroup (ZMod p) F) j (y j)) (i : ℕ) =
        y i := by
    intro y
    rw [DirectSum.sum_apply, Finset.sum_eq_single i, DirectSum.of_eq_same]
    · exact fun j _ hj => DirectSum.of_eq_of_ne _ _ _ fun h => hj (Fin.ext h.symm)
    · exact fun h => absurd (Finset.mem_univ i) h
  exact (key x).symm.trans (h1.trans (key x'))

/-- Dehomogenization takes `w_a x` to `x`, for `x ∈ Ȟ^*(F; ℤ_p)`. -/
theorem dehomogenize_pull_mul_base (a : ℕ) (x : Cech.CohomologyRing (ZMod p) F) :
    dehomogenize W hG hF (W.pull F a * baseRingMap hF x) = x := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, mul_zero, map_zero]
  | add x y hx hy => rw [map_add, mul_add, map_add, hx, hy]
  | of i x =>
    obtain ⟨y, hy, hy'⟩ : ∃ y : ∀ j : Fin (a + i + 1), Cech.CohomologyGroup (ZMod p) F j,
        (∀ j, j ≠ (⟨i, by omega⟩ : Fin (a + i + 1)) → y j = 0) ∧ y ⟨i, by omega⟩ = x := by
      classical
      refine ⟨Function.update 0 ⟨i, by omega⟩ x, fun j hj => ?_, ?_⟩
      · rw [Function.update_of_ne hj, Pi.zero_apply]
      · exact Function.update_self _ _ _
    have h1 := of_trivialEquiv W hG hF (a + i) y
    have h2 := dehomogenize_of_trivialEquiv W hG hF (a + i) y
    rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin (a + i + 1))
      (fun j _ hj => by rw [hy j hj, map_zero, map_zero, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), hy'] at h1
    rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin (a + i + 1))
      (fun j _ hj => by rw [hy j hj, map_zero]) (fun h => absurd (Finset.mem_univ _) h),
      hy'] at h2
    change _ = W.pull F (a + i - i) * _ at h1
    rw [Nat.add_sub_cancel] at h1
    exact (congrArg _ h1.symm).trans h2

/-- Every class is a sum of products `w_a · x`. -/
theorem borelRing_induction {P : BorelRing p G F → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (h : ∀ a i (x : Cech.CohomologyGroup (ZMod p) F i), P (W.pull F a * baseRingMap hF
      (DirectSum.of (Cech.CohomologyGroup (ZMod p) F) i x))) (hG : Nat.card G = p)
    (z : BorelRing p G F) : P z := by
  induction z using DirectSum.induction_on with
  | zero => exact h0
  | add x y hx hy => exact hadd x y hx hy
  | of n z =>
    obtain ⟨x, rfl⟩ := (trivialEquiv W hG hF ∅ n).surjective z
    rw [of_trivialEquiv]
    exact Finset.sum_induction _ P hadd h0 fun i _ => h _ _ _

/-- Dehomogenization preserves `1`. -/
theorem dehomogenize_one : dehomogenize W hG hF 1 = 1 := by
  have h := dehomogenize_pull_mul_base W hG hF 0 1
  rwa [map_one, mul_one, pull_zero] at h

/-- **Multiplication with `w_a`** does not change the value at `t = 1` if `a` is even or
`p = 2`. -/
theorem dehomogenize_pull_mul {a : ℕ} (ha : p = 2 ∨ Even a) (z : BorelRing p G F) :
    dehomogenize W hG hF (W.pull F a * z) = dehomogenize W hG hF z := by
  induction z using borelRing_induction W hF (hG := hG) with
  | h0 => rw [mul_zero]
  | hadd x y hx hy => rw [mul_add, map_add, map_add, hx, hy]
  | h b i x =>
    rw [← mul_assoc, pull_mul W (ha.imp_right Or.inl), dehomogenize_pull_mul_base,
      dehomogenize_pull_mul_base]

/-- The value of `w_a` at `t = 1`. -/
theorem dehomogenize_pull (a : ℕ) : dehomogenize W hG hF (W.pull F a) = 1 := by
  have h := dehomogenize_pull_mul_base W hG hF a 1
  rwa [map_one, mul_one] at h

/-- The sums of products `w_a · x` with `a` even or `p = 2`. -/
def evenPart : Submodule (ZMod p) (BorelRing p G F) :=
  Submodule.span (ZMod p) {z | ∃ (a : ℕ) (x : Cech.CohomologyRing (ZMod p) F),
    (p = 2 ∨ Even a) ∧ W.pull F a * baseRingMap hF x = z}

omit [T2Space F] in
/-- The unit lies in the even part. -/
theorem one_mem_evenPart : (1 : BorelRing p G F) ∈ evenPart W hF :=
  Submodule.subset_span ⟨0, 1, Or.inr (by decide), by rw [map_one, mul_one, pull_zero]⟩

/-- **Setting `t = 1` is multiplicative** on the sums of products `w_a · x` with `a` even or
`p = 2`. -/
theorem dehomogenize_mul {z z' : BorelRing p G F} (hz : z ∈ evenPart W hF)
    (hz' : z' ∈ evenPart W hF) : z * z' ∈ evenPart W hF ∧
      dehomogenize W hG hF (z * z') = dehomogenize W hG hF z * dehomogenize W hG hF z' := by
  induction hz using Submodule.span_induction with
  | zero => exact ⟨by rw [zero_mul]; exact zero_mem _, by rw [zero_mul, map_zero, zero_mul]⟩
  | add x y _ _ hx hy =>
    rw [add_mul, map_add, map_add, add_mul, hx.2, hy.2]
    exact ⟨add_mem hx.1 hy.1, rfl⟩
  | smul c x _ hx =>
    rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx.2]
    exact ⟨Submodule.smul_mem _ c hx.1, rfl⟩
  | mem z hz =>
    obtain ⟨a, x, ha, rfl⟩ := hz
    induction hz' using Submodule.span_induction with
    | zero => exact ⟨by rw [mul_zero]; exact zero_mem _, by rw [mul_zero, map_zero, mul_zero]⟩
    | add y y' _ _ hx hy =>
      rw [mul_add, map_add, map_add, mul_add, hx.2, hy.2]
      exact ⟨add_mem hx.1 hy.1, rfl⟩
    | smul c y _ hy =>
      rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy.2]
      exact ⟨Submodule.smul_mem _ c hy.1, rfl⟩
    | mem z' hz' =>
      obtain ⟨b, y, hb, rfl⟩ := hz'
      have hab : p = 2 ∨ Even (a + b) := by
        rcases ha with h | h
        · exact Or.inl h
        · exact hb.imp_right h.add
      have e : W.pull F a * baseRingMap hF x * (W.pull F b * baseRingMap hF y) =
          W.pull F (a + b) * baseRingMap hF (x * y) := by
        rw [map_mul, ← pull_mul W (ha.imp_right Or.inl), mul_assoc, mul_assoc,
          ← mul_assoc (baseRingMap hF x), ← pull_comm W hb, mul_assoc]
      rw [e, dehomogenize_pull_mul_base, dehomogenize_pull_mul_base, dehomogenize_pull_mul_base]
      exact ⟨Submodule.subset_span ⟨a + b, x * y, hab, rfl⟩, rfl⟩

/-- Dehomogenization preserves the powers of elements of the even part. -/
theorem dehomogenize_pow {z : BorelRing p G F} (hz : z ∈ evenPart W hF) (j : ℕ) :
    z ^ j ∈ evenPart W hF ∧ dehomogenize W hG hF (z ^ j) = dehomogenize W hG hF z ^ j := by
  induction j with
  | zero => rw [pow_zero, pow_zero]; exact ⟨one_mem_evenPart W hF, dehomogenize_one W hG hF⟩
  | succ j ih =>
    rw [pow_succ, pow_succ, ← ih.2]
    exact dehomogenize_mul W hG hF ih.1 hz

end Trivial

section TwoGroup

variable {G : Type} [Group G] (W : ClassifyingGenerators.{u} 2 G) {F : Type u} [TopologicalSpace F]
  [T2Space F] [MulAction G F] (hG : Nat.card G = 2) (hF : ∀ (g : G) (x : F), g • x = x)

include hG in
/-- For `p = 2` all classes lie in the even part. -/
theorem mem_evenPart_two (z : BorelRing 2 G F) : z ∈ evenPart W hF := by
  induction z using borelRing_induction W hF (hG := hG) with
  | h0 => exact zero_mem _
  | hadd x y hx hy => exact add_mem hx hy
  | h b i x => exact Submodule.subset_span ⟨b, _, Or.inl rfl, rfl⟩

end TwoGroup

end TopComb.CechBorel
