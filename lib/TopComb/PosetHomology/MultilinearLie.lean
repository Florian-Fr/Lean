module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.Lie.Free.Grading

/-!
# The multilinear part of the free Lie algebra

Let `V` be a set with `n` points and let `R` be a commutative ring. The multilinear part of the free
Lie algebra on `V` is spanned by the bracketed words in which each letter occurs once. The symmetric
group of `V` acts on it by the permutation of the letters.

* `TopComb.leftBracket R x l`: the bracket `⁅⋯⁅⁅x, l₀⁆, l₁⁆, ⋯⁆` of letters.
* `TopComb.word_mem_span_leftBracket`: a bracketed word in which the letter `x` occurs is a linear
  combination of the brackets `leftBracket R x l`.
* `TopComb.wordCoeff`: the coefficient of an element of the free Lie algebra at an associative word.
* `TopComb.multilinearLie R V`, `TopComb.multilinearLieRep R V`: the multilinear part and the
  representation of the symmetric group.
* `TopComb.multilinearLieBasis`: **the brackets `⁅⋯⁅⁅v, w₁⁆, w₂⁆, ⋯, wₙ₋₁⁆`**, for the words
  `v, w₁, …, wₙ₋₁` that contain each letter once and begin with a given letter `v`, are a basis of
  the multilinear part, for every commutative ring. An element has as coordinates its coefficients
  at the associative words that begin with `v`.

## References

* C. Reutenauer, *Free Lie algebras*, Oxford University Press, 1993.
* M. L. Wachs, *Poset topology: tools and applications*, arXiv:math/0602226.
-/

@[expose] public section

noncomputable section

open TauCeti.FreeLieAlgebra

namespace TopComb

attribute [local instance] LieRing.ofAssociativeRing

/-! ### Brackets from the left -/

section LeftBracket

variable (R : Type*) [CommRing R] {V : Type*}

/-- The bracket `⁅⋯⁅⁅x, l₀⁆, l₁⁆, ⋯⁆` of letters in the free Lie algebra. -/
def leftBracket (x : V) (l : List V) : FreeLieAlgebra R V :=
  l.foldl (fun a y => ⁅a, FreeLieAlgebra.of R y⁆) (FreeLieAlgebra.of R x)

@[simp]
theorem leftBracket_nil (x : V) : leftBracket R x [] = FreeLieAlgebra.of R x := rfl

theorem leftBracket_concat (x : V) (l : List V) (y : V) :
    leftBracket R x (l ++ [y]) = ⁅leftBracket R x l, FreeLieAlgebra.of R y⁆ := by
  rw [leftBracket, List.foldl_append]
  rfl

/-- The multiset of the leaves of a bracketed word. -/
def leaves : FreeMagma V → Multiset V
  | .of x => {x}
  | .mul s t => leaves s + leaves t

/-- The span of the brackets `leftBracket R x l` in which `l` has a given multiset of letters. -/
def leftBracketSpan (x : V) (S : Multiset V) : Submodule R (FreeLieAlgebra R V) :=
  Submodule.span R {a | ∃ l : List V, (l : Multiset V) = S ∧ leftBracket R x l = a}

theorem lie_word_mem_leftBracketSpan {x : V} (t : FreeMagma V) :
    ∀ {S : Multiset V} {a : FreeLieAlgebra R V}, a ∈ leftBracketSpan R x S →
      ⁅a, word R t⁆ ∈ leftBracketSpan R x (S + leaves t) := by
  induction t with
  | ih1 y =>
    intro S a ha
    refine Submodule.span_induction (p := fun a _ => ⁅a, word R (.of y)⁆ ∈
      leftBracketSpan R x (S + {y})) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨l, hl, rfl⟩
      refine Submodule.subset_span ⟨l ++ [y], ?_, ?_⟩
      · rw [← hl, ← Multiset.coe_add]
        rfl
      · rw [leftBracket_concat, word_of]
    · rw [zero_lie]
      exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      rw [add_lie]
      exact Submodule.add_mem _ ha hb
    · intro r a _ ha
      rw [smul_lie]
      exact Submodule.smul_mem _ r ha
  | ih2 s t hs ht =>
    intro S a ha
    rw [word_mul]
    change _ ∈ leftBracketSpan R x (S + (leaves s + leaves t))
    have h : ⁅a, ⁅word R s, word R t⁆⁆ = ⁅⁅a, word R s⁆, word R t⁆ - ⁅⁅a, word R t⁆, word R s⁆ := by
      rw [leibniz_lie a, ← lie_skew (word R s) ⁅a, word R t⁆]
      abel
    rw [h]
    refine Submodule.sub_mem _ ?_ ?_
    · rw [← add_assoc]
      exact ht (hs ha)
    · rw [add_comm (leaves s), ← add_assoc]
      exact hs (ht ha)

/-- **A bracketed word in which the letter `x` occurs** is a linear combination of the brackets
`⁅⋯⁅⁅x, l₀⁆, l₁⁆, ⋯⁆`, where `l` runs over the arrangements of the other leaves. -/
theorem word_mem_span_leftBracket [DecidableEq V] {x : V} (t : FreeMagma V) (hx : x ∈ leaves t) :
    word R t ∈ leftBracketSpan R x ((leaves t).erase x) := by
  induction t with
  | ih1 y =>
    obtain rfl : x = y := Multiset.mem_singleton.1 hx
    refine Submodule.subset_span ⟨[], ?_, (word_of R _).symm⟩
    exact (Multiset.erase_singleton x).symm
  | ih2 s t hs ht =>
    rw [word_mul]
    change _ ∈ leftBracketSpan R x ((leaves s + leaves t).erase x)
    by_cases h : x ∈ leaves s
    · rw [Multiset.erase_add_left_pos _ h]
      exact lie_word_mem_leftBracketSpan R t (hs h)
    · have h' : x ∈ leaves t := (Multiset.mem_add.1 hx).resolve_left h
      rw [Multiset.erase_add_right_pos _ h', add_comm, ← lie_skew]
      exact Submodule.neg_mem _ (lie_word_mem_leftBracketSpan R s (ht h'))

theorem exists_word_eq_leftBracket (x : V) (l : List V) :
    ∃ t : FreeMagma V, leaves t = x ::ₘ (l : Multiset V) ∧ word R t = leftBracket R x l := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨.of x, rfl, word_of R x⟩
  | append_singleton l y ih =>
    obtain ⟨t, ht, h⟩ := ih
    refine ⟨t * .of y, ?_, ?_⟩
    · change leaves t + {y} = _
      rw [ht, ← Multiset.coe_add, Multiset.cons_add]
      rfl
    · rw [leftBracket_concat, ← h, word_mul, word_of]

end LeftBracket

/-! ### Coefficients at associative words -/

section Coeff

variable (R : Type*) [CommRing R] {V : Type*}

/-- The homomorphism from the free Lie algebra to the free associative algebra, whose elements are
the linear combinations of the associative words. -/
def toWordAlgebra : FreeLieAlgebra R V →ₗ⁅R⁆ MonoidAlgebra R (FreeMonoid V) :=
  FreeLieAlgebra.lift R fun x => MonoidAlgebra.single (FreeMonoid.of x) 1

/-- The coefficient of an element of the free Lie algebra at an associative word. -/
def wordCoeff (l : List V) : FreeLieAlgebra R V →ₗ[R] R where
  toFun a := (toWordAlgebra R a).coeff (FreeMonoid.ofList l)
  map_add' a b := by rw [map_add]; rfl
  map_smul' r a := by rw [map_smul]; rfl

variable {R}

theorem wordCoeff_of [DecidableEq V] (l : List V) (x : V) :
    wordCoeff R l (FreeLieAlgebra.of R x) = if l = [x] then 1 else 0 := by
  change (toWordAlgebra R (FreeLieAlgebra.of R x)).coeff _ = _
  rw [toWordAlgebra, FreeLieAlgebra.lift_of_apply, MonoidAlgebra.coeff_single]
  split_ifs with h
  · rw [h]
    exact Finsupp.single_eq_same
  · exact Finsupp.single_eq_of_ne fun e => h (congrArg FreeMonoid.toList e)

/-- The coefficients of a bracket with a letter: the coefficient of `⁅a, y⁆` at a word is the
coefficient of `a` at the word without its last letter if this letter is `y`, minus the coefficient
of `a` at the word without its first letter if this letter is `y`. -/
theorem wordCoeff_lie_of [DecidableEq V] (a : FreeLieAlgebra R V) (y : V) {l l₁ l₂ : List V}
    {x₁ x₂ : V} (h₁ : l = l₁ ++ [x₁]) (h₂ : l = x₂ :: l₂) :
    wordCoeff R l ⁅a, FreeLieAlgebra.of R y⁆ =
      (if x₁ = y then wordCoeff R l₁ a else 0) - if x₂ = y then wordCoeff R l₂ a else 0 := by
  change (toWordAlgebra R ⁅a, FreeLieAlgebra.of R y⁆).coeff _ = _
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, MonoidAlgebra.coeff_sub,
    Finsupp.sub_apply]
  have hy : toWordAlgebra R (FreeLieAlgebra.of R y) =
      MonoidAlgebra.single (FreeMonoid.of y) 1 := FreeLieAlgebra.lift_of_apply _ y
  rw [hy]
  congr 1
  · split_ifs with h
    · rw [h₁, h]
      exact (MonoidAlgebra.coeff_mul_single_mul _ _ _ _).trans (mul_one _)
    · refine MonoidAlgebra.coeff_mul_single_of_forall_mul_ne _ _ fun d hd => h ?_
      have : FreeMonoid.toList d ++ [y] = l₁ ++ [x₁] :=
        (congrArg FreeMonoid.toList hd).trans h₁
      exact (List.append_inj' this rfl).2 |> List.singleton_inj.1 |>.symm
  · split_ifs with h
    · rw [h₂, h]
      exact (MonoidAlgebra.coeff_single_mul_mul _ _ _ _).trans (one_mul _)
    · refine MonoidAlgebra.coeff_single_mul_of_forall_mul_ne _ _ fun d hd => h ?_
      have : y :: FreeMonoid.toList d = x₂ :: l₂ := (congrArg FreeMonoid.toList hd).trans h₂
      exact (List.cons.inj this).1.symm

/-- For a letter `v` that is not in `l` and not in `l'`, the coefficient of `⁅⋯⁅⁅v, l₀⁆, l₁⁆, ⋯⁆` at
the associative word `v l'₀ l'₁ ⋯` is `1` for `l' = l` and `0` otherwise. -/
theorem wordCoeff_cons_leftBracket [DecidableEq V] {v : V} {l : List V} (hl : v ∉ l) :
    ∀ l' : List V, wordCoeff R (v :: l') (leftBracket R v l) = if l' = l then 1 else 0 := by
  induction l using List.reverseRecOn with
  | nil =>
    intro l'
    rw [leftBracket_nil, wordCoeff_of]
    simp
  | append_singleton l y ih =>
    intro l'
    have hy : v ≠ y := fun h => hl (h ▸ List.mem_append_right l (List.mem_singleton_self v))
    rw [leftBracket_concat]
    rcases List.eq_nil_or_concat l' with rfl | ⟨l₁, z, rfl⟩
    · rw [wordCoeff_lie_of _ y (l := [v]) (l₁ := []) (x₁ := v) rfl rfl, ite_eq_right hy, sub_zero,
        ite_eq_right (by simp)]
    · rw [List.concat_eq_append, wordCoeff_lie_of _ y (l := v :: (l₁ ++ [z])) (l₁ := v :: l₁)
        (x₁ := z) rfl rfl,
        ite_eq_right hy, sub_zero, ih (fun h => hl (List.mem_append_left _ h))]
      by_cases hz : z = y
      · subst hz
        simp
      · simp [hz]

end Coeff

/-! ### The action of the permutations of the letters -/

section Action

variable (R : Type*) [CommRing R] (V : Type*)

/-- The symmetric group of `V` acts on the free Lie algebra on `V` by the permutation of the
letters. -/
def freeLieRep : Representation R (Equiv.Perm V) (FreeLieAlgebra R V) where
  toFun σ := (FreeLieAlgebra.lift R fun x => FreeLieAlgebra.of R (σ x) :
    FreeLieAlgebra R V →ₗ⁅R⁆ FreeLieAlgebra R V)
  map_one' := by
    have h : (FreeLieAlgebra.lift R fun x => FreeLieAlgebra.of R ((1 : Equiv.Perm V) x)) =
        LieHom.id := FreeLieAlgebra.hom_ext fun x => FreeLieAlgebra.lift_of_apply _ x
    rw [h]
    rfl
  map_mul' σ τ := by
    have h : (FreeLieAlgebra.lift R fun x => FreeLieAlgebra.of R ((σ * τ) x)) =
        (FreeLieAlgebra.lift R fun x => FreeLieAlgebra.of R (σ x)).comp
          (FreeLieAlgebra.lift R fun x => FreeLieAlgebra.of R (τ x)) :=
      FreeLieAlgebra.hom_ext fun x => by
        rw [FreeLieAlgebra.lift_of_apply, LieHom.comp_apply, FreeLieAlgebra.lift_of_apply,
          FreeLieAlgebra.lift_of_apply]
        rfl
    rw [h]
    rfl

variable {R V}

theorem freeLieRep_of (σ : Equiv.Perm V) (x : V) :
    freeLieRep R V σ (FreeLieAlgebra.of R x) = FreeLieAlgebra.of R (σ x) :=
  FreeLieAlgebra.lift_of_apply _ x

theorem freeLieRep_lie (σ : Equiv.Perm V) (a b : FreeLieAlgebra R V) :
    freeLieRep R V σ ⁅a, b⁆ = ⁅freeLieRep R V σ a, freeLieRep R V σ b⁆ :=
  LieHom.map_lie _ a b

theorem freeLieRep_word (σ : Equiv.Perm V) (t : FreeMagma V) :
    freeLieRep R V σ (word R t) = word R (FreeMagma.map σ t) := by
  induction t with
  | ih1 x => rw [word_of, freeLieRep_of, FreeMagma.map_of, word_of]
  | ih2 s t hs ht => rw [word_mul, freeLieRep_lie, hs, ht, map_mul, word_mul]

theorem leaves_map (σ : Equiv.Perm V) (t : FreeMagma V) :
    leaves (FreeMagma.map σ t) = (leaves t).map σ := by
  induction t with
  | ih1 x => exact (Multiset.map_singleton σ x).symm
  | ih2 s t hs ht =>
    rw [map_mul]
    change leaves _ + leaves _ = Multiset.map σ (leaves s + leaves t)
    rw [hs, ht, Multiset.map_add]

/-- The permutation of the letters permutes the coefficients. -/
theorem wordCoeff_freeLieRep (σ : Equiv.Perm V) (l : List V) (a : FreeLieAlgebra R V) :
    wordCoeff R (l.map σ) (freeLieRep R V σ a) = wordCoeff R l a := by
  have h : (toWordAlgebra R).comp
      (FreeLieAlgebra.lift R fun x : V => FreeLieAlgebra.of R (σ x)) =
        (MonoidAlgebra.mapDomainAlgHom R R (FreeMonoid.map σ)).toLieHom.comp (toWordAlgebra R) :=
    FreeLieAlgebra.hom_ext fun x => by
      rw [LieHom.comp_apply, LieHom.comp_apply, FreeLieAlgebra.lift_of_apply, toWordAlgebra,
        FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply]
      change _ = MonoidAlgebra.mapDomain (FreeMonoid.map σ) _
      rw [MonoidAlgebra.mapDomain_single, FreeMonoid.map_of]
  have hinj : Function.Injective (FreeMonoid.map σ) := fun x y hxy =>
    congrArg FreeMonoid.ofList (List.map_injective_iff.2 σ.injective
      (congrArg FreeMonoid.toList hxy))
  have h' := congrArg (fun F : FreeLieAlgebra R V →ₗ⁅R⁆ MonoidAlgebra R (FreeMonoid V) =>
    (F a).coeff (FreeMonoid.ofList (l.map σ))) h
  exact h'.trans (Finsupp.mapDomain_apply_of_injective hinj (toWordAlgebra R a).coeff
    (FreeMonoid.ofList l))

end Action

/-! ### The multilinear part -/

section Multilinear

variable (R : Type*) [CommRing R] (V : Type*) [Fintype V]

/-- The multilinear part of the free Lie algebra on `V`: the span of the bracketed words in which
each letter occurs once. -/
def multilinearLie : Submodule R (FreeLieAlgebra R V) :=
  Submodule.span R (word R '' {t | leaves t = Finset.univ.val})

variable {R V} in
theorem freeLieRep_mem_multilinearLie (σ : Equiv.Perm V) {a : FreeLieAlgebra R V}
    (ha : a ∈ multilinearLie R V) : freeLieRep R V σ a ∈ multilinearLie R V := by
  refine (Submodule.span_le (p := (multilinearLie R V).comap (freeLieRep R V σ))).2 ?_ ha
  rintro _ ⟨t, ht, rfl⟩
  refine Submodule.subset_span ⟨FreeMagma.map σ t, ?_, (freeLieRep_word σ t).symm⟩
  rw [Set.mem_ofPred_eq, leaves_map, ht]
  exact congrArg Finset.val (Finset.map_univ_equiv σ)

/-- **The representation of the symmetric group on the multilinear part of the free Lie algebra**,
by the permutation of the letters. -/
def multilinearLieRep : Representation R (Equiv.Perm V) (multilinearLie R V) where
  toFun σ := (freeLieRep R V σ).restrict fun _ ha => freeLieRep_mem_multilinearLie σ ha
  map_one' := LinearMap.ext fun a => Subtype.ext (by
    rw [LinearMap.coe_restrict_apply, map_one]
    rfl)
  map_mul' σ τ := LinearMap.ext fun a => Subtype.ext (by
    rw [LinearMap.coe_restrict_apply, map_mul]
    rfl)

theorem coe_multilinearLieRep_apply (σ : Equiv.Perm V) (a : multilinearLie R V) :
    (multilinearLieRep R V σ a : FreeLieAlgebra R V) = freeLieRep R V σ a := rfl

variable {V} {n : ℕ}

/-- The bracket `⁅⋯⁅⁅w₀, w₁⁆, w₂⁆, ⋯, wₙ⁆` of a word that contains each letter once. -/
def wordBracket (w : Fin (n + 1) ≃ V) : multilinearLie R V :=
  ⟨leftBracket R (w 0) (List.ofFn fun i => w i.succ), by
    obtain ⟨t, ht, h⟩ := exists_word_eq_leftBracket R (w 0) (List.ofFn fun i => w i.succ)
    refine Submodule.subset_span ⟨t, ?_, h⟩
    rw [Set.mem_ofPred_eq, ht, Multiset.cons_coe, ← List.ofFn_succ (f := w)]
    refine (Multiset.Nodup.ext (Multiset.coe_nodup.2 (List.nodup_ofFn.2 w.injective))
      Finset.univ.nodup).2 fun x => ?_
    rw [Multiset.mem_coe, List.mem_ofFn]
    exact ⟨fun _ => Finset.mem_univ x, fun _ => w.surjective x⟩⟩

theorem coe_wordBracket (w : Fin (n + 1) ≃ V) : (wordBracket R w : FreeLieAlgebra R V) =
    leftBracket R (w 0) (List.ofFn fun i => w i.succ) := rfl

variable {R} in
theorem wordCoeff_wordBracket [DecidableEq V] {w w' : Fin (n + 1) ≃ V} (h : w' 0 = w 0) :
    wordCoeff R (List.ofFn w') (wordBracket R w) = if w' = w then 1 else 0 := by
  have hl : w 0 ∉ List.ofFn fun i => w i.succ := by
    rw [List.mem_ofFn]
    rintro ⟨i, hi⟩
    exact Fin.succ_ne_zero i (w.injective hi)
  rw [coe_wordBracket, List.ofFn_succ, h, wordCoeff_cons_leftBracket hl]
  refine ite_congr (propext ⟨fun e => ?_, fun e => by rw [e]⟩) (fun _ => rfl) fun _ => rfl
  refine Equiv.ext fun i => ?_
  induction i using Fin.cases with
  | zero => exact h
  | succ i => exact congrFun (List.ofFn_injective e) i

/-- The words that begin with `v` span the multilinear part. -/
theorem span_range_wordBracket (hV : Fintype.card V = n + 1) (v : V) :
    Submodule.span R (Set.range fun w : {w : Fin (n + 1) ≃ V // w 0 = v} => wordBracket R w.1) =
      ⊤ := by
  classical
  refine eq_top_iff.2 fun a _ => ?_
  suffices h : multilinearLie R V ≤ (Submodule.span R (Set.range
      fun w : {w : Fin (n + 1) ≃ V // w 0 = v} => wordBracket R w.1)).map
        (multilinearLie R V).subtype by
    obtain ⟨b, hb, hab⟩ := h a.2
    rwa [← Subtype.ext hab]
  rw [Submodule.map_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨t, ht, rfl⟩
  have hv : v ∈ leaves t := by
    rw [ht]
    exact Finset.mem_univ v
  refine (Submodule.span_mono ?_) (word_mem_span_leftBracket R t hv)
  rintro _ ⟨l, hl, rfl⟩
  have hcons : ((v :: l : List V) : Multiset V) = Finset.univ.val := by
    rw [← Multiset.cons_coe, hl, Multiset.cons_erase hv, ht]
  have hnd : (v :: l).Nodup := Multiset.coe_nodup.1 (hcons ▸ Finset.univ.nodup)
  have hmem (x : V) : x ∈ v :: l := by
    rw [← Multiset.mem_coe, hcons]
    exact Finset.mem_univ x
  have hlen : (v :: l).length = n + 1 := by
    rw [← hV, ← Multiset.coe_card, hcons]
    rfl
  obtain rfl : l.length = n := Nat.succ_injective hlen
  let w : Fin (l.length + 1) ≃ V := hnd.getEquivOfForallMemList _ hmem
  refine ⟨wordBracket R w, ⟨⟨w, rfl⟩, rfl⟩, ?_⟩
  change leftBracket R v (List.ofFn fun i : Fin l.length => l.get i) = _
  rw [List.ofFn_get]

/-- **A basis of the multilinear part of the free Lie algebra**: the brackets
`⁅⋯⁅⁅v, w₁⁆, w₂⁆, ⋯, wₙ⁆` for the words `v, w₁, …, wₙ` that contain each letter once and begin with
a given letter `v`. -/
def multilinearLieBasis (hV : Fintype.card V = n + 1) (v : V) :
    Module.Basis {w : Fin (n + 1) ≃ V // w 0 = v} R (multilinearLie R V) :=
  Module.Basis.mk (v := fun w => wordBracket R w.1) (by
    classical
    rw [Fintype.linearIndependent_iff]
    intro g hg w'
    have h := congrArg (fun a : multilinearLie R V => wordCoeff R (List.ofFn w'.1) a) hg
    simp only [Submodule.coe_sum, map_sum, Submodule.coe_smul, map_smul, Submodule.coe_zero,
      map_zero, smul_eq_mul] at h
    rw [Finset.sum_eq_single w' (fun w _ hw => ?_) fun h => (h (Finset.mem_univ _)).elim,
      wordCoeff_wordBracket rfl, ite_eq_left rfl, mul_one] at h
    · exact h
    · rw [wordCoeff_wordBracket (w'.2.trans w.2.symm),
        ite_eq_right fun e => hw (Subtype.ext e.symm), mul_zero])
    (span_range_wordBracket R hV v).ge

@[simp]
theorem multilinearLieBasis_apply (hV : Fintype.card V = n + 1) (v : V)
    (w : {w : Fin (n + 1) ≃ V // w 0 = v}) :
    multilinearLieBasis R hV v w = wordBracket R w.1 :=
  Module.Basis.mk_apply _ _ w

/-- The coordinates of an element of the multilinear part are its coefficients at the associative
words that begin with `v`. -/
theorem multilinearLieBasis_repr_apply (hV : Fintype.card V = n + 1) (v : V)
    (a : multilinearLie R V) (w : {w : Fin (n + 1) ≃ V // w 0 = v}) :
    (multilinearLieBasis R hV v).repr a w = wordCoeff R (List.ofFn w.1) a := by
  classical
  have h : (Finsupp.lapply w).comp (multilinearLieBasis R hV v).repr.toLinearMap =
      (wordCoeff R (List.ofFn w.1)).comp (multilinearLie R V).subtype := by
    refine (multilinearLieBasis R hV v).ext fun w' => ?_
    change (multilinearLieBasis R hV v).repr (multilinearLieBasis R hV v w') w =
      wordCoeff R (List.ofFn w.1) (multilinearLieBasis R hV v w')
    rw [Module.Basis.repr_self, multilinearLieBasis_apply,
      wordCoeff_wordBracket (w.2.trans w'.2.symm), Finsupp.single_apply]
    exact ite_congr (propext ⟨fun e => congrArg _ e.symm, fun e => Subtype.ext e.symm⟩)
      (fun _ => rfl) fun _ => rfl
  exact LinearMap.congr_fun h a

end Multilinear

end TopComb
