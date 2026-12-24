module

public import TopComb.AcyclicCat.Moebius
public import TopComb.AcyclicCat.Nerve
public import TopComb.AcyclicCat.Stack
public import TopComb.Trisp.EulerCharacteristic

/-!
# Hall's theorem for posets and acyclic categories

P. Hall's theorem says that the value `μ ⊥ ⊤` of the Möbius function of a finite bounded poset `P`
is the reduced Euler characteristic of the order complex of `P ∖ {⊥, ⊤}`. The same holds for a
finite acyclic category with an initial object `s` and a terminal object `t ≠ s`, with the nerve
in place of the order complex (D. Kozlov, *Combinatorial Algebraic Topology*, Theorems 10.24 and
10.26). In both cases the two distinguished objects must be different: if `P` has one element, then
`μ ⊥ ⊤ = 1`, but the reduced Euler characteristic of the empty complex is `-1`.

The proof uses sums over the chains of arrows that are not identities, the nondegenerate simplices
of the nerve. Such a chain is an object or an arrow followed by a shorter chain; this gives the
recursion for the Möbius function.

## Main definitions and results

* `TopComb.AcyclicCat.precompEquiv`: a nondegenerate `(n + 1)`-simplex of the nerve is a
  nondegenerate `n`-simplex together with an arrow to its first vertex.
* `TopComb.AcyclicCat.finsum_moebius_mul`, `moebius_eq_finsum_chains`: the Möbius function as an
  alternating sum over chains.
* `TopComb.AcyclicCat.moebius_eq_reducedTrispEulerChar`: Hall's theorem for a finite acyclic
  category with an initial and a terminal object.
* `TopComb.AcyclicCat.moebius_eq_reducedTrispEulerChar_interval`: the value of the Möbius function
  of an interval finite acyclic category at an arrow that is not an identity is the reduced Euler
  characteristic of the open interval of the arrow.
* `TopComb.AcyclicCat.mu_eq_reducedEulerChar`: Hall's theorem for the open intervals of a locally
  finite poset; `mu_bot_top_eq_reducedEulerChar` for a finite bounded poset.
-/

@[expose] public section

open CategoryTheory Opposite Simplicial SSet

universe v u

namespace TopComb.AcyclicCat

variable {C : Type u} [Category.{v} C]

section Finite

variable [IsAcyclicCat C]

theorem lt_card_of_nonDegenerate [Finite C] {n : ℕ} (s : (nerve C).nonDegenerate n) :
    n < Nat.card C := by
  have h := Nat.card_le_card_of_injective (α := Fin (n + 1)) _
    ((mem_nonDegenerate_iff_injective s.1).1 s.2)
  rwa [Nat.card_fin, Nat.succ_le_iff] at h

instance finite_nonDegenerate_nerve [Finite C] [∀ x y : C, Finite (x ⟶ y)] (n : ℕ) :
    Finite ((nerve C).nonDegenerate n) := by
  refine Finite.of_injective (β := Σ f : Fin (n + 1) → C, ∀ i : Fin n, f i.castSucc ⟶ f i.succ)
    (fun s => ⟨s.1.obj, fun i => s.1.map (homOfLE i.castSucc_le_succ)⟩) fun s t h => ?_
  refine (nonDegenerateEquivChain C n).injective ?_
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
  exact (Chain.mk.injEq ..).mpr ⟨h₁, h₂⟩

end Finite

section Precomp

variable [IsAcyclicCat C]

/-- A chain of `n + 1` arrows that are not identities consists of its first arrow and of a chain of
`n` arrows. -/
def precompEquiv (C : Type u) [Category.{v} C] [IsAcyclicCat C] (n : ℕ) :
    (Σ s : (nerve C).nonDegenerate n, Σ z : C, {_f : z ⟶ s.1.obj 0 // z ≠ s.1.obj 0}) ≃
      (nerve C).nonDegenerate (n + 1) where
  toFun p := ⟨ComposableArrows.precomp p.1.1 p.2.2.1, by
    refine (mem_nonDegenerate_iff_ne (C := C) (n := n + 1) _).2 fun i => ?_
    refine Fin.cases p.2.2.2 (fun i => ?_) i
    exact (mem_nonDegenerate_iff_ne p.1.1).1 p.1.2 i⟩
  invFun s := ⟨⟨ComposableArrows.δ₀ (C := C) s.1, (mem_nonDegenerate_iff_ne (C := C) (n := n) _).2
      fun i => (mem_nonDegenerate_iff_ne s.1).1 s.2 i.succ⟩,
    s.1.obj 0, s.1.map (homOfLE (Fin.castSucc_le_succ (0 : Fin (n + 1)))),
    (mem_nonDegenerate_iff_ne s.1).1 s.2 0⟩
  left_inv _ := rfl
  right_inv s := by
    refine Subtype.ext (ComposableArrows.ext_succ (C := C) (n := n) rfl rfl ?_)
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end Precomp

section ChainSums

variable [IsAcyclicCat C] [Finite C] [∀ x y : C, Finite (x ⟶ y)]

open scoped Classical in
/-- The sum over all chains of `n` arrows that are not identities and that start at `x`, where a
chain `a₀ ⟶ ⋯ ⟶ aₙ` has the weight `a a₀ ⋯ a aₙ * w aₙ`. -/
noncomputable def chainSum (a w : C → ℤ) (n : ℕ) (x : C) : ℤ :=
  letI := Fintype.ofFinite ((nerve C).nonDegenerate n)
  ∑ s : (nerve C).nonDegenerate n, if s.1.obj 0 = x then
    (∏ i : Fin (n + 1), a (s.1.obj i)) * w (s.1.obj (Fin.last n)) else 0

/-- The number of arrows from `x` to `y` that are not identities. -/
noncomputable def numArrows (x y : C) : ℤ := Nat.card {_f : x ⟶ y // x ≠ y}

omit [IsAcyclicCat C] in
theorem chainSum_zero (a w : C → ℤ) (x : C) : chainSum a w 0 x = a x * w x := by
  classical
  let _ := Fintype.ofFinite ((nerve C).nonDegenerate 0)
  let s₀ : (nerve C).nonDegenerate 0 :=
    ⟨ComposableArrows.mk₀ x, (nerve C).nonDegenerate_zero ▸ Set.mem_univ _⟩
  refine (Finset.sum_eq_single s₀ (fun s _ hs => ite_eq_right fun h => hs ?_)
    fun h => absurd (Finset.mem_univ _) h).trans ?_
  · exact Subtype.ext (ComposableArrows.ext₀ (C := C) h)
  · refine (ite_eq_left rfl).trans ?_
    rw [Fin.prod_univ_one]
    rfl

theorem chainSum_eq_zero (a w : C → ℤ) {n : ℕ} (h : Nat.card C ≤ n) (x : C) :
    chainSum a w n x = 0 :=
  Finset.sum_eq_zero fun s _ => absurd (lt_card_of_nonDegenerate s) h.not_gt

theorem chainSum_succ [Fintype C] (a w : C → ℤ) (n : ℕ) (x : C) :
    chainSum a w (n + 1) x = a x * ∑ y, numArrows x y * chainSum a w n y := by
  classical
  let _ (n) := Fintype.ofFinite ((nerve C).nonDegenerate n)
  let _ (x y : C) := Fintype.ofFinite {_f : x ⟶ y // x ≠ y}
  let W (s : (nerve C).nonDegenerate n) : ℤ :=
    (∏ i : Fin (n + 1), a (s.1.obj i)) * w (s.1.obj (Fin.last n))
  have h₁ : chainSum a w (n + 1) x =
      ∑ s : (nerve C).nonDegenerate n, a x * (numArrows x (s.1.obj 0) * W s) := by
    refine (Fintype.sum_equiv (precompEquiv C n) (fun p => if p.2.1 = x then
      a p.2.1 * W p.1 else 0) _ fun p => ?_).symm.trans ?_
    · change _ = if p.2.1 = x then _ else _
      refine if_congr Iff.rfl ?_ rfl
      change _ = (∏ i : Fin (n + 1 + 1), a ((ComposableArrows.precomp p.1.1 p.2.2.1).obj i)) *
        w (p.1.1.obj (Fin.last n))
      rw [Fin.prod_univ_succ, mul_assoc]
      rfl
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fintype.sum_sigma, Finset.sum_eq_single x]
      · simp [numArrows]
        ring
      · exact fun z _ hz => Finset.sum_eq_zero fun f _ => ite_eq_right hz
      · exact fun h => absurd (Finset.mem_univ _) h
  have h₂ (y : C) : chainSum a w n y = ∑ s : (nerve C).nonDegenerate n,
      if s.1.obj 0 = y then W s else 0 := rfl
  simp only [h₂, Finset.mul_sum (s := (Finset.univ : Finset ((nerve C).nonDegenerate n)))]
  rw [h₁, ← Finset.mul_sum]
  refine congrArg (a x * ·) (Eq.trans (Finset.sum_congr rfl fun s _ => ?_) Finset.sum_comm)
  simp

/-- The alternating sum over all chains that start at `x`, with the weights of `chainSum`. -/
noncomputable def altChainSum (a w : C → ℤ) (x : C) : ℤ :=
  ∑ n ∈ Finset.range (Nat.card C), (-1) ^ n * chainSum a w n x

/-- **The recursion for alternating sums over chains.** A chain that starts at `x` is either `x` or
an arrow `x ⟶ y` that is not an identity, followed by a chain that starts at `y`. -/
theorem altChainSum_eq [Fintype C] (a w : C → ℤ) (x : C) :
    altChainSum a w x = a x * (w x - ∑ y, numArrows x y * altChainSum a w y) := by
  have h : altChainSum a w x =
      ∑ n ∈ Finset.range (Nat.card C + 1), (-1) ^ n * chainSum a w n x := by
    rw [Finset.sum_range_succ, chainSum_eq_zero a w le_rfl, mul_zero, add_zero, altChainSum]
  rw [h, Finset.sum_range_succ', pow_zero, one_mul, chainSum_zero, mul_sub, add_comm,
    sub_eq_add_neg]
  congr 1
  simp only [chainSum_succ, altChainSum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun n _ => ?_
  ring

omit [∀ x y : C, Finite (x ⟶ y)] in
/-- A sum over the nondegenerate simplices of the nerve, by dimension. -/
theorem finsum_bd_eq [∀ n, Fintype ((nerve C).nonDegenerate n)] (F : Bd C → ℤ) : ∑ᶠ σ, F σ =
    ∑ n ∈ Finset.range (Nat.card C), ∑ s : (nerve C).nonDegenerate n, F (N.mk s.1 s.2) := by
  let e : (Σ n : Fin (Nat.card C), (nerve C).nonDegenerate n) ≃ Bd C :=
    { toFun := fun p => N.mk p.2.1 p.2.2
      invFun := fun σ => ⟨⟨σ.dim, lt_card_of_nonDegenerate ⟨σ.simplex, σ.nonDegenerate⟩⟩,
        ⟨σ.simplex, σ.nonDegenerate⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun σ => by
        obtain ⟨n, s, rfl⟩ := σ.mk_surjective
        rfl }
  rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Fintype.sum_sigma,
    ← Fin.sum_univ_eq_sum_range fun n => ∑ s : (nerve C).nonDegenerate n, F (N.mk s.1 s.2)]
  rfl

open scoped Classical in
theorem altChainSum_eq_finsum (a w : C → ℤ) (x : C) : altChainSum a w x =
    ∑ᶠ σ : Bd C, if σ.simplex.obj 0 = x then (-1) ^ σ.dim *
      ((∏ i : Fin (σ.dim + 1), a (σ.simplex.obj i)) * w (σ.simplex.obj (Fin.last σ.dim)))
      else 0 := by
  let _ (n) := Fintype.ofFinite ((nerve C).nonDegenerate n)
  rw [finsum_bd_eq]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [chainSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact mul_ite_zero _ _ _

omit [Finite C] in
/-- The sum over the arrows from `x` that are not identities, by their targets. -/
theorem finsum_under_eq_sum [Fintype C] (x : C) (f : C → ℤ) :
    ∑ᶠ u : {u : Under x // ¬ MorphismProperty.identities C u.hom}, f u.1.right =
      ∑ y, numArrows x y * f y := by
  let _ (y : C) := Fintype.ofFinite {_f : x ⟶ y // x ≠ y}
  let e : (Σ y : C, {_f : x ⟶ y // x ≠ y}) ≃
      {u : Under x // ¬ MorphismProperty.identities C u.hom} :=
    { toFun := fun p => ⟨Under.mk p.2.1, fun h => p.2.2 ((identities_iff _).1 h)⟩
      invFun := fun u => ⟨u.1.right, u.1.hom, fun h => u.2 ((identities_iff _).2 h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun y _ => ?_
  change ∑ _p : {_f : x ⟶ y // x ≠ y}, f y = _
  rw [Finset.sum_const, Finset.card_univ, numArrows, Nat.card_eq_fintype_card, nsmul_eq_mul]

open scoped Classical in
/-- **The Möbius function by chains.** For a function `w` on the objects of a finite acyclic
category, the sum `∑ μ m * w y` over all arrows `m : x ⟶ y` from `x` is the alternating sum
`∑ (-1) ^ n * w aₙ` over all chains `x = a₀ ⟶ ⋯ ⟶ aₙ` of arrows that are not identities. -/
theorem finsum_moebius_mul (w : C → ℤ) (x : C) :
    ∑ᶠ u : Under x, moebius ℤ C u.hom * w u.right = ∑ᶠ σ : Bd C,
      if σ.simplex.obj 0 = x then (-1) ^ σ.dim * w (σ.simplex.obj (Fin.last σ.dim)) else 0 := by
  let _ := Fintype.ofFinite C
  have h := (moebius_inversion ℤ (altChainSum (fun _ => 1) w) w).1 fun x => by
    rw [finsum_under, finsum_under_eq_sum, altChainSum_eq]
    ring
  have h' := (h x).symm
  rw [altChainSum_eq_finsum] at h'
  simpa using h'

open scoped Classical in
/-- **The Möbius function on the objects by chains.** For a terminal object `t`, the value of `μ` at
the arrow `x ⟶ t` is the alternating sum `∑ (-1) ^ n` over all chains `x = a₀ ⟶ ⋯ ⟶ aₙ = t` of `n`
arrows that are not identities. -/
theorem moebius_eq_finsum_chains {t : C} (ht : Limits.IsTerminal t) (x : C) :
    moebius ℤ C (ht.from x) = ∑ᶠ σ : Bd C,
      if σ.simplex.obj 0 = x ∧ σ.simplex.obj (Fin.last σ.dim) = t then (-1) ^ σ.dim else 0 := by
  have h := finsum_moebius_mul (fun y => if y = t then 1 else 0) x
  rw [finsum_eq_single _ (Under.mk (ht.from x))] at h
  · simpa [ite_and] using h
  · intro u hu
    rw [ite_eq_right, mul_zero]
    intro h
    refine hu ?_
    obtain ⟨⟨⟨⟩⟩, a, p⟩ := u
    obtain rfl : a = t := h
    exact congrArg Under.mk (ht.hom_ext p (ht.from x))

end ChainSums

section Deletion

variable [IsAcyclicCat C]

/-- The nondegenerate simplices of the nerve of `C ∖ S` are the nondegenerate simplices of the nerve
of `C` without a vertex in `S`. -/
def bdDeletionEquiv (C : Type u) [Category.{v} C] [IsAcyclicCat C] (S : Set C) :
    Bd (Deletion C S) ≃ {σ : Bd C // ∀ i : Fin (σ.dim + 1), σ.simplex.obj i ∉ S} where
  toFun σ := ⟨N.mk (X := nerve C) (n := σ.dim) (σ.simplex ⋙ ObjectProperty.ι _)
    ((mem_nonDegenerate_iff_ne _).2 fun i h => (mem_nonDegenerate_iff_ne σ.simplex).1
      σ.nonDegenerate i (ObjectProperty.FullSubcategory.ext h)),
    fun i => (σ.simplex.obj i).property⟩
  invFun σ := N.mk (X := nerve (Deletion C S)) (n := σ.1.dim)
    (ObjectProperty.lift _ σ.1.simplex σ.2)
    ((mem_nonDegenerate_iff_ne _).2 fun i h => (mem_nonDegenerate_iff_ne σ.1.simplex).1
      σ.1.nonDegenerate i (congrArg (fun x => x.obj) h))
  left_inv σ := by
    obtain ⟨n, s, rfl⟩ := σ.mk_surjective
    rfl
  right_inv σ := by
    obtain ⟨σ, hσ⟩ := σ
    obtain ⟨n, s, rfl⟩ := σ.mk_surjective
    rfl

/-- The Euler characteristic of the nerve of `C ∖ S` as a sum over chains of `C`. -/
theorem trispEulerChar_deletion [Fintype C] [∀ x y : C, Finite (x ⟶ y)] (S : Set C) :
    trispEulerChar (nerve (Deletion C S)) =
      ∑ x, altChainSum (Sᶜ.indicator 1) 1 x := by
  classical
  let _ (n) := Fintype.ofFinite ((nerve C).nonDegenerate n)
  have h : trispEulerChar (nerve (Deletion C S)) =
      ∑ᶠ σ : Bd C, if ∀ i : Fin (σ.dim + 1), σ.simplex.obj i ∉ S then (-1) ^ σ.dim else 0 := by
    refine (finsum_eq_of_bijective (bdDeletionEquiv C S) (bdDeletionEquiv C S).bijective
      (g := fun σ => (-1) ^ σ.1.dim) fun σ => rfl).trans ?_
    refine (finsum_subtype_eq_finsum_cond (f := fun σ : Bd C => (-1 : ℤ) ^ σ.dim) _).trans ?_
    exact finsum_congr fun σ => by split_ifs with h <;> simp [h]
  rw [h, finsum_bd_eq]
  simp only [altChainSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.mul_sum]
  simp only [chainSum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), Pi.one_apply, mul_one]
  by_cases hs : ∀ i : Fin (n + 1), s.1.obj i ∉ S
  · refine (ite_eq_left hs).trans ?_
    rw [Finset.prod_eq_one fun i _ => Set.indicator_of_mem (s := Sᶜ) (hs i) _, mul_one]
    rfl
  · refine (ite_eq_right hs).trans ?_
    push Not at hs
    obtain ⟨i, hi⟩ := hs
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (Set.indicator_of_notMem (s := Sᶜ) (fun h => h hi) _), mul_zero]

end Deletion

section Hall

variable [IsAcyclicCat C] [Finite C] [∀ x y : C, Finite (x ⟶ y)]

/-- **Hall's theorem for acyclic categories.** Let `C` be a finite acyclic category with an initial
object `s` and a terminal object `t ≠ s`. The Möbius function has at the arrow `s ⟶ t` the reduced
Euler characteristic of the nerve of `C ∖ {s, t}` as its value. -/
theorem moebius_eq_reducedTrispEulerChar {s t : C} (hs : Limits.IsInitial s)
    (ht : Limits.IsTerminal t) (hst : s ≠ t) : moebius ℤ C (ht.from s) =
      reducedTrispEulerChar (nerve (Deletion C {s, t})) := by
  classical
  let _ := Fintype.ofFinite C
  let G : C → ℤ := altChainSum (({s, t} : Set C)ᶜ.indicator 1) 1
  let c : ℤ := reducedTrispEulerChar (nerve (Deletion C {s, t}))
  have hc : c = ∑ x, G x - 1 := congrArg (· - 1) (trispEulerChar_deletion {s, t})
  have hG (x : C) : G x = ({s, t} : Set C)ᶜ.indicator 1 x *
      (1 - ∑ y, numArrows x y * G y) := altChainSum_eq _ _ x
  have hGs : G s = 0 := by rw [hG, Set.indicator_of_notMem (by simp), zero_mul]
  have hGt : G t = 0 := by rw [hG, Set.indicator_of_notMem (by simp), zero_mul]
  have hself (x : C) : numArrows x x = 0 := by
    have : IsEmpty {_f : x ⟶ x // x ≠ x} := ⟨fun f => f.2 rfl⟩
    simp [numArrows]
  have hnt {x : C} (hx : x ≠ t) : numArrows x t = 1 := by
    have : Unique {_f : x ⟶ t // x ≠ t} :=
      ⟨⟨⟨ht.from x, hx⟩⟩, fun f => Subtype.ext (ht.hom_ext _ _)⟩
    simp [numArrows]
  have hsn {x : C} (hx : s ≠ x) : numArrows s x = 1 := by
    have : Unique {_f : s ⟶ x // s ≠ x} :=
      ⟨⟨⟨hs.to x, hx⟩⟩, fun f => Subtype.ext (hs.hom_ext _ _)⟩
    simp [numArrows]
  have hns (x : C) : numArrows x s = 0 := by
    have : IsEmpty {_f : x ⟶ s // x ≠ s} := ⟨fun f => f.2 (IsAcyclicCat.obj_eq f.1 (hs.to x))⟩
    simp [numArrows]
  let f : C → ℤ := fun x => (if x = t then 1 else 0) - G x + if x = s then c else 0
  have key := (eq_moebius_iff_of_isTerminal ht f).2 ⟨?_, fun x hx => ?_⟩ s
  · rw [← key]
    simp [f, hst, hGs, c]
  · simp [f, hst.symm, hGt]
  · have hsum : ∑ y, numArrows x y * f y = 1 - ∑ y, numArrows x y * G y := by
      simp only [f, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hnt hx, hns, zero_mul,
        add_zero]
    rw [finsum_under_eq_sum, hsum]
    by_cases hxs : x = s
    · subst hxs
      have : ∑ y, numArrows x y * G y = ∑ y, G y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : x = y
        · rw [← hy, hGs, mul_zero]
        · rw [hsn hy, one_mul]
      simp only [f, hx, hGs, this, hc]
      simp
    · simp only [f]
      rw [hG x, Set.indicator_of_mem (by simp [hx, hxs]), ite_eq_right hx,
        ite_eq_right hxs, Pi.one_apply]
      ring

end Hall

section Intervals

variable [IsAcyclicCat C] [IsIntervalFinite C] {x y : C} {m : x ⟶ y}

omit [IsAcyclicCat C] in
instance finite_factorisation_hom (d e : Factorisation m) : Finite (d ⟶ e) :=
  Finite.of_injective (β := Factorisation d.π) (fun f => ⟨e.mid, f.h, e.π, f.h_π⟩) fun _ _ h =>
    Factorisation.Hom.ext (eq_of_heq (Factorisation.mk.inj h).2.1)

omit [IsIntervalFinite C] in
/-- An arrow of the interval of `m` is an identity if and only if the arrow between the middle
objects is an identity. -/
theorem factorisation_identities_iff {d e : Factorisation m} (f : d ⟶ e) :
    MorphismProperty.identities _ f ↔ MorphismProperty.identities C f.h := by
  constructor
  · rintro ⟨_⟩
    exact ⟨_⟩
  · intro h
    refine (identities_iff f).2 ?_
    obtain ⟨h', he⟩ := (identities_iff_eqToHom _).1 h
    have : IsIso f.h := he ▸ inferInstance
    exact skeletal ⟨factorisationIsoMk (asIso f.h) f.ι_h f.h_π⟩

omit [IsAcyclicCat C] [IsIntervalFinite C] in
variable (m) in
/-- The arrows from `d` in the interval of `m` are the factorisations of the second arrow of `d`. -/
def underFactorisationEquivπ (d : Factorisation m) : Under d ≃ Factorisation d.π where
  toFun u := ⟨u.right.mid, u.hom.h, u.right.π, u.hom.h_π⟩
  invFun e := Under.mk (Y := (⟨e.mid, d.ι ≫ e.ι, e.π, by rw [Category.assoc, e.ι_π, d.ι_π]⟩ :
    Factorisation m)) ⟨e.ι, rfl, e.ι_π⟩
  left_inv := by
    have key {z : C} {i : x ⟶ z} {p : z ⟶ y} (h : i ≫ p = m) {f : d.mid ⟶ z} (h₁ : d.ι ≫ f = i)
        (h₂ : f ≫ p = d.π) :
        (Under.mk (Y := (⟨z, d.ι ≫ f, p, by rw [h₁, h]⟩ : Factorisation m))
          (⟨f, rfl, h₂⟩ : Factorisation.Hom d ⟨z, d.ι ≫ f, p, _⟩) : Under d) =
        Under.mk (Y := (⟨z, i, p, h⟩ : Factorisation m))
          (⟨f, h₁, h₂⟩ : Factorisation.Hom d ⟨z, i, p, h⟩) := by
      subst h₁
      rfl
    rintro ⟨⟨⟨⟩⟩, ⟨z, i, p, h⟩, ⟨f, h₁, h₂⟩⟩
    exact key h h₁ h₂
  right_inv _ := rfl

/-- The Möbius function of the interval of an arrow, at the arrows to the terminal object. -/
theorem moebius_factorisation (d : Factorisation m) :
    moebius ℤ (Factorisation m) (Factorisation.IsTerminal_terminal.from d) = moebius ℤ C d.π := by
  refine ((eq_moebius_iff_of_isTerminal Factorisation.IsTerminal_terminal
    fun d : Factorisation m => moebius ℤ C d.π).2 ⟨moebius_id y, fun d hd => ?_⟩ d).symm
  rw [moebius_eq_neg_sum' fun h => hd (factorisation_eq_terminal h)]
  congr 1
  let e : {u : Under d // ¬ MorphismProperty.identities _ u.hom} ≃
      {e : Factorisation d.π // ¬ MorphismProperty.identities C e.ι} :=
    (underFactorisationEquivπ m d).subtypeEquiv fun u =>
      not_congr (factorisation_identities_iff u.hom)
  exact (finsum_eq_of_bijective e e.bijective fun _ => rfl).symm

/-- **Hall's theorem for intervals.** If `m` is an arrow of an interval finite acyclic category that
is not an identity, then `μ m` is the reduced Euler characteristic of the nerve of the open
interval of `m`, the category of the factorisations of `m` into two arrows that are not
identities. -/
theorem moebius_eq_reducedTrispEulerChar_interval (hm : ¬ MorphismProperty.identities C m) :
    moebius ℤ C m = reducedTrispEulerChar (nerve
      (Deletion (Factorisation m) {Factorisation.initial, Factorisation.terminal})) := by
  rw [← moebius_eq_reducedTrispEulerChar Factorisation.IsInitial_initial
    Factorisation.IsTerminal_terminal, moebius_factorisation]
  · rfl
  · intro h
    exact hm ((identities_iff m).2 (congrArg (fun d => d.mid) h))

end Intervals

section Posets

/-- An equivalence of acyclic categories induces an isomorphism of the nerves. -/
def nerveIsoOfEquivalence {D : Type u} [Category.{v} D] [IsAcyclicCat C] [IsAcyclicCat D]
    (e : C ≌ D) : nerve C ≅ nerve D where
  hom := nerveMap e.functor
  inv := nerveMap e.inverse
  hom_inv_id := Eq.trans (b := nerveMap (e.functor ⋙ e.inverse)) rfl
    ((congrArg nerveMap (functor_comp_inverse e)).trans rfl)
  inv_hom_id := Eq.trans (b := nerveMap (e.inverse ⋙ e.functor)) rfl
    ((congrArg nerveMap (inverse_comp_functor e)).trans rfl)

/-- Isomorphic posets have order complexes with the same reduced Euler characteristic. -/
theorem reducedEulerChar_orderComplex_congr {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : (TauCeti.AbstractSimplicialComplex.orderComplex P).reducedEulerChar =
      (TauCeti.AbstractSimplicialComplex.orderComplex Q).reducedEulerChar := by
  rw [← reducedTrispEulerChar_nerve, ← reducedTrispEulerChar_nerve, reducedTrispEulerChar,
    trispEulerChar_eq_of_iso (nerveIsoOfEquivalence e.equivalence), reducedTrispEulerChar]

/-- For a poset, the open interval of an arrow `x ⟶ y` is the open interval between `x` and `y`. -/
def deletionFactorisationEquivIoo {P : Type*} [PartialOrder P] {x y : P} (m : x ⟶ y) :
    Deletion (Factorisation m) {Factorisation.initial, Factorisation.terminal} ≌
      Set.Ioo x y where
  functor :=
    { obj := fun d => ⟨d.obj.mid, lt_of_le_of_ne (leOfHom d.obj.ι) fun h => d.property
          (Or.inl (factorisation_eq_initial ((identities_iff _).2 h))),
        lt_of_le_of_ne (leOfHom d.obj.π) fun h => d.property
          (Or.inr (factorisation_eq_terminal ((identities_iff _).2 h)))⟩
      map := fun f => homOfLE (leOfHom f.hom.h) }
  inverse :=
    { obj := fun z => ⟨⟨z, homOfLE z.2.1.le, homOfLE z.2.2.le, Subsingleton.elim _ _⟩, by
        rintro (h | h)
        · exact z.2.1.ne' (congrArg (fun d => d.mid) h)
        · exact z.2.2.ne (congrArg (fun d => d.mid) h)⟩
      map := fun f => ⟨⟨homOfLE (leOfHom f), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩ }
  unitIso := NatIso.ofComponents (fun d => Iso.refl _) fun f =>
    ObjectProperty.hom_ext _ (Factorisation.Hom.ext (Subsingleton.elim _ _))
  counitIso := NatIso.ofComponents (fun z => Iso.refl _) fun _ => Subsingleton.elim _ _

variable {P : Type u} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]

/-- **Hall's theorem for posets.** For `x < y` in a locally finite poset, `μ x y` is the reduced
Euler characteristic of the order complex of the open interval between `x` and `y`. -/
theorem mu_eq_reducedEulerChar (k : Type*) [Ring k] {x y : P} (h : x < y) :
    IncidenceAlgebra.mu k x y =
      ((TauCeti.AbstractSimplicialComplex.orderComplex (Set.Ioo x y)).reducedEulerChar : k) := by
  rw [← moebius_eq_mu k (homOfLE h.le), moebius_eq_intCast,
    moebius_eq_reducedTrispEulerChar_interval fun h' => h.ne ((identities_iff _).1 h'),
    ← reducedTrispEulerChar_nerve, reducedTrispEulerChar,
    trispEulerChar_eq_of_iso (nerveIsoOfEquivalence (deletionFactorisationEquivIoo _)),
    reducedTrispEulerChar]

/-- **Hall's theorem** for a finite poset `P` with a least element `⊥` and a greatest element
`⊤ ≠ ⊥`: the value `μ ⊥ ⊤` is the reduced Euler characteristic of the order complex of
`P ∖ {⊥, ⊤}`. -/
theorem mu_bot_top_eq_reducedEulerChar (k : Type*) [Ring k] [BoundedOrder P] [Nontrivial P] :
    IncidenceAlgebra.mu k (⊥ : P) ⊤ = ((TauCeti.AbstractSimplicialComplex.orderComplex
      {x : P // x ≠ ⊥ ∧ x ≠ ⊤}).reducedEulerChar : k) := by
  rw [mu_eq_reducedEulerChar k bot_lt_top]
  refine congrArg _ (reducedEulerChar_orderComplex_congr ?_)
  exact
    { toFun := fun x => ⟨x.1, x.2.1.ne', x.2.2.ne⟩
      invFun := fun x => ⟨x.1, bot_lt_iff_ne_bot.2 x.2.1, lt_top_iff_ne_top.2 x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

end Posets

end TopComb.AcyclicCat
