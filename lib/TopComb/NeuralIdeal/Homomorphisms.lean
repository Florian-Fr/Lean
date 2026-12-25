module

public import TopComb.NeuralIdeal.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Ring homomorphisms that preserve neural ideals

R. A. Jeffs, M. Omar and N. Youngs, *Neural ideal preserving homomorphisms* (arXiv:1612.06150),
determine the ring homomorphisms between polynomial rings over the field with two elements that map
every neural ideal onto a neural ideal.

## Main results

* `TopComb.NeuralIdeal.preservesNeuralIdeals_iff`: these are the surjective homomorphisms that send
  every pseudomonomial to a pseudomonomial or to zero.
* `TopComb.NeuralIdeal.preservesNeuralIdeals_iff_exists_comp`: these are the compositions of a bit
  flipping map, a permutation of the variables and a restriction map.
* `TopComb.NeuralIdeal.PreservesNeuralIdeals.image_neuralIdeal`: the image of `J_C` is `J_D`, where
  `D` consists of the words `d` whose pullback `wordMap φ d` lies in `C`. The three basic cases are
  `TopComb.NeuralIdeal.image_neuralIdeal_permMap`, `TopComb.NeuralIdeal.image_neuralIdeal_bitFlip`
  and `TopComb.NeuralIdeal.image_neuralIdeal_restrictionMap`.
* `TopComb.NeuralIdeal.fieldCode_permCode`, `TopComb.NeuralIdeal.fieldCode_bitFlipCode`,
  `TopComb.NeuralIdeal.fieldCode_restrictCode`: the corresponding operations on receptive fields.
* `TopComb.NeuralIdeal.PreservesNeuralIdeals.canonicalForm_subset`: the canonical form of the image
  is contained in the image of the canonical form.
-/

@[expose] public section

open MvPolynomial Finset

namespace TopComb.NeuralIdeal

variable {ι κ μ : Type*}

section WordMap

variable [Fintype ι]

/-- The word that a homomorphism `φ` assigns to the word `d`: the neurons `i` for which `φ(x_i)` has
the value one at `d`. -/
noncomputable def wordMap (φ : MvPolynomial ι (ZMod 2) →+* MvPolynomial κ (ZMod 2))
    (d : Finset κ) : Finset ι :=
  Finset.univ.filter fun i => evalWord d (φ (X i)) = 1

theorem mem_wordMap {φ : MvPolynomial ι (ZMod 2) →+* MvPolynomial κ (ZMod 2)} {d : Finset κ}
    {i : ι} : i ∈ wordMap φ d ↔ evalWord d (φ (X i)) = 1 := by
  simp [wordMap]

/-- The value of `φ(f)` at `d` is the value of `f` at `wordMap φ d`. -/
theorem evalWord_map (φ : MvPolynomial ι (ZMod 2) →+* MvPolynomial κ (ZMod 2)) (d : Finset κ)
    (f : MvPolynomial ι (ZMod 2)) : evalWord d (φ f) = evalWord (wordMap φ d) f := by
  classical
  have : (evalWord d).comp φ = evalWord (wordMap φ d) := ringHom_ext fun i => by
    rw [RingHom.comp_apply, evalWord_X]
    split_ifs with h
    · exact mem_wordMap.mp h
    · by_contra h0
      exact h (mem_wordMap.mpr (ne_zero_iff_eq_one.mp h0))
  exact congrArg (fun g : MvPolynomial ι (ZMod 2) →+* ZMod 2 => g f) this

theorem wordMap_injective {φ : MvPolynomial ι (ZMod 2) →+* MvPolynomial κ (ZMod 2)}
    (hφ : Function.Surjective φ) : Function.Injective (wordMap φ) := fun d d' h => by
  ext j
  obtain ⟨g, hg⟩ := hφ (X j)
  rw [← evalWord_X_eq_one, ← hg, evalWord_map, h, ← evalWord_map, hg, evalWord_X_eq_one]

end WordMap

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- A ring homomorphism preserves neural ideals if it maps every neural ideal onto a neural
ideal. -/
def PreservesNeuralIdeals (φ : MvPolynomial ι (ZMod 2) →+* MvPolynomial κ (ZMod 2)) : Prop :=
  ∀ C : Set (Finset ι), ∃ D : Set (Finset κ),
    φ '' (neuralIdeal C : Set _) = neuralIdeal D

variable {φ : MvPolynomial ι (ZMod 2) →+* MvPolynomial κ (ZMod 2)}

theorem PreservesNeuralIdeals.comp
    {ψ : MvPolynomial κ (ZMod 2) →+* MvPolynomial μ (ZMod 2)} (hψ : PreservesNeuralIdeals ψ)
    (hφ : PreservesNeuralIdeals φ) : PreservesNeuralIdeals (ψ.comp φ) := by
  intro C
  obtain ⟨D, hD⟩ := hφ C
  obtain ⟨D', hD'⟩ := hψ D
  exact ⟨D', by rw [← hD', ← hD, RingHom.coe_comp, Set.image_comp]⟩

theorem PreservesNeuralIdeals.surjective (h : PreservesNeuralIdeals φ) :
    Function.Surjective φ := by
  obtain ⟨D, hD⟩ := h ∅
  have h1 : (1 : MvPolynomial κ (ZMod 2)) ∈ neuralIdeal D := by
    rw [← SetLike.mem_coe, ← hD, neuralIdeal_empty]
    exact ⟨1, trivial, map_one φ⟩
  intro g
  have : g ∈ (neuralIdeal D : Set _) := by
    rw [(Ideal.eq_top_iff_one _).mpr h1]
    trivial
  rw [← hD] at this
  obtain ⟨f, -, hf⟩ := this
  exact ⟨f, hf⟩

/-- **Lemma 3.1 of arXiv:1612.06150.** A ring homomorphism preserves neural ideals if and only if it
is surjective and sends every pseudomonomial to a pseudomonomial or to zero. -/
theorem preservesNeuralIdeals_iff : PreservesNeuralIdeals φ ↔
    Function.Surjective φ ∧ ∀ f, IsPseudomonomial f → IsPseudomonomial (φ f) ∨ φ f = 0 := by
  constructor
  · refine fun h => ⟨h.surjective, fun f hf => ?_⟩
    have hspan := span_eq_neuralIdeal (S := {f}) fun g hg =>
      Or.inl (Set.mem_singleton_iff.mp hg ▸ hf)
    obtain ⟨D, hD⟩ := h {c | ∀ g ∈ ({f} : Set _), evalWord c g = 0}
    rw [← hspan] at hD
    have hfD : φ f ∈ (neuralIdeal D : Set _) :=
      hD ▸ ⟨f, Ideal.subset_span (Set.mem_singleton f), rfl⟩
    by_cases hu : D = Set.univ
    · right
      rw [hu, neuralIdeal_univ] at hfD
      exact hfD
    · left
      obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem D).mp hu
      have hv' : indicatorPseudomonomial v ∈ (neuralIdeal D : Set _) := indicator_mem_neuralIdeal hv
      rw [← hD] at hv'
      obtain ⟨g, hg, hgv⟩ := hv'
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hg
      exact isPseudomonomial_of_dvd (isPseudomonomial_indicator v)
        ⟨φ a, by rw [← hgv, map_mul]⟩
  · rintro ⟨hsurj, hpm⟩ C
    have hmap : φ '' (neuralIdeal C : Set _) = (Ideal.map φ (neuralIdeal C) : Set _) := by
      ext g
      exact (Ideal.mem_map_iff_of_surjective φ hsurj).symm
    refine ⟨{c | ∀ f ∈ φ '' (indicatorPseudomonomial '' Cᶜ), evalWord c f = 0}, ?_⟩
    rw [hmap, neuralIdeal, Ideal.map_span, span_eq_neuralIdeal]
    rintro _ ⟨_, ⟨v, -, rfl⟩, rfl⟩
    exact hpm _ (isPseudomonomial_indicator v)

/-! ### Images of the variables -/

omit [DecidableEq κ] in
/-- The square of `1 - x_j` divides no pseudomonomial. -/
theorem not_sq_dvd {f : MvPolynomial κ (ZMod 2)} (hf : IsPseudomonomial f) (j : κ) :
    ¬ (1 - X j) * (1 - X j) ∣ f := by
  intro h
  have h1 := (isPseudomonomial_of_dvd hf h).mem_multilinear
  have h2 := (isPseudomonomial_of_dvd hf (dvd_of_mul_right_dvd h)).mem_multilinear
  -- both polynomials have degree at most one in every variable and the same values
  have h3 := eq_zero_of_evalWord (Submodule.sub_mem _ h1 h2) fun c => by
    have key : ∀ a : ZMod 2, a * a - a = 0 := by decide
    rw [map_sub, map_mul]
    exact key _
  have h4 : (1 - X j) * -X j = (0 : MvPolynomial κ (ZMod 2)) := by
    rw [← h3]
    ring
  exact mul_ne_zero (prime_one_sub_X j).ne_zero (neg_ne_zero.mpr (X_ne_zero j)) h4

/-- The images of the variables under a homomorphism that preserves neural ideals. Up to the
replacement of `φ(x_i)` by `1 - φ(x_i)` for the `i` outside `wordMap φ ∅`, the image is one or
`1 - x_j`, and every `j` occurs for exactly one `i`. The last clause describes the word map. -/
theorem PreservesNeuralIdeals.exists_index (h : PreservesNeuralIdeals φ) :
    ∃ V : ι → Finset κ, (∀ i, (V i).card ≤ 1) ∧ (∀ j, ∃! i, j ∈ V i) ∧
      (∀ i, (if i ∈ wordMap φ ∅ then φ (X i) else 1 - φ (X i)) = pseudomonomial ∅ (V i)) ∧
        ∀ d i, i ∈ wordMap φ d ↔ (i ∈ wordMap φ ∅ ↔ Disjoint (V i) d) := by
  obtain ⟨hsurj, hpm⟩ := preservesNeuralIdeals_iff.mp h
  set c := wordMap φ ∅ with hc
  let y : ι → MvPolynomial κ (ZMod 2) := fun i => if i ∈ c then φ (X i) else 1 - φ (X i)
  have hprod : φ (indicatorPseudomonomial c) = ∏ i, y i := by
    rw [indicatorPseudomonomial, pseudomonomial, map_mul, map_prod, map_prod,
      ← Finset.prod_mul_prod_compl c]
    congr 1
    · exact Finset.prod_congr rfl fun i hi => (ite_eq_left hi).symm
    · exact Finset.prod_congr rfl fun i hi => by
        simp only [y]
        rw [ite_eq_right (Finset.mem_compl.mp hi), map_sub, map_one]
  have hev : evalWord ∅ (∏ i, y i) = 1 := by
    rw [← hprod, evalWord_map, ← hc, evalWord_indicator_self]
  have hP : IsPseudomonomial (∏ i, y i) := by
    rw [← hprod]
    refine (hpm _ (isPseudomonomial_indicator c)).resolve_right fun h0 => ?_
    rw [← hprod, h0, map_zero] at hev
    exact zero_ne_one hev
  have hy : ∀ i, ∃ V, y i = pseudomonomial ∅ V := by
    intro i
    obtain ⟨σ, τ, -, hσ⟩ := isPseudomonomial_of_dvd hP
      (Finset.dvd_prod_of_mem y (Finset.mem_univ i))
    have h1 : evalWord ∅ (y i) = 1 := by
      rw [map_prod] at hev
      exact ne_zero_iff_eq_one.mp
        (Finset.prod_ne_zero_iff.mp (hev ▸ one_ne_zero) i (Finset.mem_univ i))
    rw [hσ, evalWord_pseudomonomial_eq_one, Finset.subset_empty] at h1
    exact ⟨τ, by rw [hσ, h1.1]⟩
  choose V hV using hy
  have hdisj : ∀ i i', i ≠ i' → Disjoint (V i) (V i') := by
    refine fun i i' hne => Finset.disjoint_left.mpr fun j hj hj' => not_sq_dvd hP j ?_
    have hd : ∀ k, j ∈ V k → (1 - X j) ∣ y k := fun k hk => by
      rw [hV, pseudomonomial, Finset.prod_empty, one_mul]
      exact Finset.dvd_prod_of_mem _ hk
    refine (mul_dvd_mul (hd i hj) (hd i' hj')).trans ?_
    rw [← Finset.prod_pair (f := y) hne]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
  -- the word map in terms of the sets `V i`
  have hword : ∀ d i, i ∈ wordMap φ d ↔ (i ∈ c ↔ Disjoint (V i) d) := by
    intro d i
    have h1 : evalWord d (y i) = 1 ↔ Disjoint (V i) d := by
      rw [hV, evalWord_pseudomonomial_eq_one]
      simp
    rw [mem_wordMap, ← h1]
    by_cases hi : i ∈ c
    · simp [y, hi]
    · simp only [y, hi, ite_false, map_sub, map_one, sub_eq_self, false_iff]
      rw [← ne_zero_iff_eq_one]
  have hinj := wordMap_injective hsurj
  refine ⟨V, fun i => ?_, fun j => ?_, hV, hword⟩
  · refine Finset.card_le_one.mpr fun j hj k hk => ?_
    by_contra hne
    refine hne (Finset.singleton_injective (hinj (Finset.ext fun i' => ?_)))
    rw [hword {j}, hword {k}]
    by_cases hi : i = i'
    · subst hi
      simp [hj, hk]
    · have h1 := Finset.disjoint_left.mp (hdisj i i' hi) hj
      have h2 := Finset.disjoint_left.mp (hdisj i i' hi) hk
      simp [h1, h2]
  · have hex : ∃ i, j ∈ V i := by
      by_contra! hcon
      refine Finset.singleton_ne_empty j (hinj (Finset.ext fun i => ?_))
      rw [hword {j}, hword ∅]
      simp [hcon i]
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, hi, fun i' hi' => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj i' i hne) hi' hi

/-- **Lemma 3.3 of arXiv:1612.06150.** Let `φ` preserve neural ideals. For every `j` there is a
unique `i` with `φ(x_i) ∈ {x_j, 1 - x_j}`, and the images of the other variables are constant. -/
theorem PreservesNeuralIdeals.map_X (h : PreservesNeuralIdeals φ) :
    (∀ j, ∃! i, φ (X i) = X j ∨ φ (X i) = 1 - X j) ∧
      ∀ i, φ (X i) = 0 ∨ φ (X i) = 1 ∨ ∃ j, φ (X i) = X j ∨ φ (X i) = 1 - X j := by
  obtain ⟨V, hcard, hex, hV, hword⟩ := h.exists_index
  have h1 : ∀ i j, V i = {j} → φ (X i) = X j ∨ φ (X i) = 1 - X j := by
    intro i j hij
    have := hV i
    rw [hij, pseudomonomial, Finset.prod_empty, one_mul, Finset.prod_singleton] at this
    split_ifs at this
    · exact Or.inr this
    · exact Or.inl (sub_right_injective this)
  have h2 : ∀ i j, j ∈ V i → V i = {j} := fun i j hj =>
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hj, fun k hk =>
      Finset.card_le_one.mp (hcard i) k hk j hj⟩
  constructor
  · intro j
    obtain ⟨i, hi, huniq⟩ := hex j
    refine ⟨i, h1 i j (h2 i j hi), fun i' hi' => huniq i' ?_⟩
    by_contra hj
    -- the value at the word `{j}` agrees with the value at the empty word
    have h3 := hword {j} i'
    rw [Finset.disjoint_singleton_right] at h3
    simp only [hj, not_false_eq_true, iff_true] at h3
    rw [mem_wordMap, mem_wordMap] at h3
    rcases hi' with h4 | h4 <;> rw [h4] at h3 <;> simp [evalWord_X] at h3
  · intro i
    rcases (V i).eq_empty_or_nonempty with h0 | ⟨j, hj⟩
    · have := hV i
      rw [h0, pseudomonomial, Finset.prod_empty, Finset.prod_empty, one_mul] at this
      split_ifs at this
      · exact Or.inr (Or.inl this)
      · exact Or.inl (by simpa using this)
    · exact Or.inr (Or.inr ⟨j, h1 i j (h2 i j hj)⟩)

/-! ### Images of neural ideals -/

/-- The image of the neural ideal of `C` is the neural ideal of the words whose pullback lies in
`C`. -/
theorem PreservesNeuralIdeals.image_neuralIdeal (h : PreservesNeuralIdeals φ)
    (C : Set (Finset ι)) :
    φ '' (neuralIdeal C : Set _) = neuralIdeal (wordMap φ ⁻¹' C) := by
  obtain ⟨D, hD⟩ := h C
  have : D = wordMap φ ⁻¹' C := by
    ext d
    rw [mem_iff_forall_evalWord, Set.mem_preimage, mem_iff_forall_evalWord]
    constructor
    · intro hd f hf
      rw [← evalWord_map]
      exact hd _ (by rw [← SetLike.mem_coe, ← hD]; exact ⟨f, hf, rfl⟩)
    · intro hd f hf
      rw [← SetLike.mem_coe, ← hD] at hf
      obtain ⟨g, hg, rfl⟩ := hf
      rw [evalWord_map]
      exact hd g hg
  rw [hD, this]

/-- **Corollary 3.4 of arXiv:1612.06150.** Every neural ideal is the image of a neural ideal under
a homomorphism that preserves neural ideals. -/
theorem PreservesNeuralIdeals.exists_image_eq (h : PreservesNeuralIdeals φ)
    (D : Set (Finset κ)) : ∃ C : Set (Finset ι), φ '' (neuralIdeal C : Set _) = neuralIdeal D :=
  ⟨wordMap φ '' D, by
    rw [h.image_neuralIdeal, Set.preimage_image_eq _ (wordMap_injective h.surjective)]⟩

/-! ### Permutations, bit flips and restrictions -/

omit [Fintype ι] [DecidableEq ι] in
/-- The automorphism `x_i ↦ x_{λ(i)}` of a permutation `λ` of the neurons. -/
noncomputable def permMap (e : Equiv.Perm ι) :
    MvPolynomial ι (ZMod 2) →+* MvPolynomial ι (ZMod 2) := (rename e : _ →ₐ[ZMod 2] _).toRingHom

omit [Fintype ι] [DecidableEq ι] in
theorem permMap_X (e : Equiv.Perm ι) (i : ι) : permMap e (X i) = X (e i) := by
  simp [permMap]

/-- The restriction map `ω_{m,m'}`: it fixes the first `m` variables, sends the variables with
index from `m` to `m' - 1` to zero and the remaining variables to one, where the indices start at
zero. -/
noncomputable def restrictionMap (n m m' : ℕ) :
    MvPolynomial (Fin n) (ZMod 2) →+* MvPolynomial (Fin m) (ZMod 2) :=
  (aeval fun i => if h : i.1 < m then X ⟨i, h⟩ else if i.1 < m' then 0 else 1 :
    _ →ₐ[ZMod 2] _).toRingHom

theorem restrictionMap_X (n m m' : ℕ) (i : Fin n) : restrictionMap n m m' (X i) =
    if h : i.1 < m then X ⟨i, h⟩ else if i.1 < m' then 0 else 1 := by
  simp [restrictionMap]

/-- The code of the words `λ(c)`, `c ∈ C`. -/
def permCode (e : Equiv.Perm ι) (C : Set (Finset ι)) : Set (Finset ι) :=
  (fun c => c.map e.toEmbedding) '' C

/-- The code of the symmetric differences `c ∆ T`, `c ∈ C`. -/
def bitFlipCode (T : Finset ι) (C : Set (Finset ι)) : Set (Finset ι) :=
  (fun c => symmDiff c T) '' C

/-- The word `u ∪ {i | m' ≤ i}` on `n` neurons for a word `u` on the first `m` neurons. -/
def extendWord (n : ℕ) {m : ℕ} (m' : ℕ) (u : Finset (Fin m)) : Finset (Fin n) :=
  Finset.univ.filter fun i => (∃ j ∈ u, j.1 = i.1) ∨ m' ≤ i.1

/-- The restriction of `C` to `(m, m')`: the words `u` on the first `m` neurons for which
`u ∪ {i | m' ≤ i}` belongs to `C`. -/
def restrictCode {n : ℕ} (m m' : ℕ) (C : Set (Finset (Fin n))) : Set (Finset (Fin m)) :=
  {u | extendWord n m' u ∈ C}

theorem preservesNeuralIdeals_permMap (e : Equiv.Perm ι) : PreservesNeuralIdeals (permMap e) := by
  refine preservesNeuralIdeals_iff.mpr ⟨fun f => ⟨permMap e.symm f, ?_⟩, ?_⟩
  · have : (permMap e).comp (permMap e.symm) = RingHom.id (MvPolynomial ι (ZMod 2)) :=
      ringHom_ext fun i => by simp [permMap_X]
    exact congrArg (fun g : MvPolynomial ι (ZMod 2) →+* _ => g f) this
  · rintro _ ⟨σ, τ, hd, rfl⟩
    refine Or.inl ⟨σ.map e.toEmbedding, τ.map e.toEmbedding,
      (Finset.disjoint_map _).mpr hd, ?_⟩
    simp [pseudomonomial, permMap_X, map_prod]

theorem preservesNeuralIdeals_bitFlip (T : Finset ι) : PreservesNeuralIdeals (bitFlip T) := by
  refine preservesNeuralIdeals_iff.mpr ⟨(bitFlipEquiv T).surjective, ?_⟩
  rintro _ ⟨σ, τ, hd, rfl⟩
  -- the image is the product of the factors over the parts of `σ` and `τ` inside and outside `T`
  refine Or.inl ⟨σ \ T ∪ τ ∩ T, τ \ T ∪ σ ∩ T, ?_, ?_⟩
  · rw [Finset.disjoint_left] at hd ⊢
    intro i
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    have := @hd i
    tauto
  · have h1 : ∀ s : Finset ι, ∏ i ∈ s, bitFlip T (X i) =
        (∏ i ∈ s \ T, X i) * ∏ i ∈ s ∩ T, (1 - X i) := by
      intro s
      rw [mul_comm, ← Finset.prod_inter_mul_prod_sdiff s T]
      congr 1
      · exact Finset.prod_congr rfl fun i hi => by
          rw [bitFlip_X, ite_eq_left (Finset.mem_inter.mp hi).2]
      · exact Finset.prod_congr rfl fun i hi => by
          rw [bitFlip_X, ite_eq_right (Finset.mem_sdiff.mp hi).2]
    have h2 : ∀ s : Finset ι, ∏ i ∈ s, (1 - bitFlip T (X i)) =
        (∏ i ∈ s ∩ T, X i) * ∏ i ∈ s \ T, (1 - X i) := by
      intro s
      rw [← Finset.prod_inter_mul_prod_sdiff s T]
      congr 1
      · exact Finset.prod_congr rfl fun i hi => by
          rw [bitFlip_X, ite_eq_left (Finset.mem_inter.mp hi).2, sub_sub_cancel]
      · exact Finset.prod_congr rfl fun i hi => by
          rw [bitFlip_X, ite_eq_right (Finset.mem_sdiff.mp hi).2]
    have hd1 : Disjoint (σ \ T) (τ ∩ T) := Finset.disjoint_left.mpr fun i hi hi' =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hi').2
    have hd2 : Disjoint (τ \ T) (σ ∩ T) := Finset.disjoint_left.mpr fun i hi hi' =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hi').2
    simp only [pseudomonomial, map_mul, map_prod, map_sub, map_one]
    rw [h1, h2, Finset.prod_union hd1, Finset.prod_union hd2]
    ring

theorem preservesNeuralIdeals_restrictionMap {n m m' : ℕ} (h : m ≤ m') (h' : m' ≤ n) :
    PreservesNeuralIdeals (restrictionMap n m m') := by
  have hX : ∀ j : Fin m, restrictionMap n m m' (X (Fin.castLE (h.trans h') j)) = X j := by
    intro j
    rw [restrictionMap_X]
    simp
  refine preservesNeuralIdeals_iff.mpr ⟨fun f => ⟨rename (Fin.castLE (h.trans h')) f, ?_⟩, ?_⟩
  · have : (restrictionMap n m m').comp (rename (Fin.castLE (h.trans h')) :
        _ →ₐ[ZMod 2] MvPolynomial (Fin n) (ZMod 2)).toRingHom = RingHom.id _ :=
      ringHom_ext fun j => by simpa using hX j
    exact congrArg (fun g : MvPolynomial (Fin m) (ZMod 2) →+* _ => g f) this
  · rintro _ ⟨σ, τ, hd, rfl⟩
    by_cases h0 : (∃ i ∈ σ, m ≤ i.1 ∧ i.1 < m') ∨ ∃ i ∈ τ, m' ≤ i.1
    · right
      rw [pseudomonomial, map_mul, map_prod, map_prod]
      rcases h0 with ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1⟩
      · rw [Finset.prod_eq_zero hi, zero_mul]
        rw [restrictionMap_X]
        simp [not_lt.mpr h1, h2]
      · rw [Finset.prod_eq_zero (s := τ) hi, mul_zero]
        rw [map_sub, restrictionMap_X]
        simp [not_lt.mpr h1, not_lt.mpr (h.trans h1)]
    · left
      push Not at h0
      let e : Fin m ↪ Fin n := Fin.castLEEmb (h.trans h')
      have key : ∀ (s : Finset (Fin n))
          (g : MvPolynomial (Fin n) (ZMod 2) → MvPolynomial (Fin m) (ZMod 2)),
          (∀ i ∈ s, m ≤ i.1 → g (X i) = 1) →
            ∏ i ∈ s, g (X i) = ∏ j with e j ∈ s, g (X (e j)) := by
        intro s g hg
        rw [← Finset.prod_map _ e fun i => g (X i)]
        refine (Finset.prod_subset (fun i hi => ?_) fun i hi hi' => hg i hi ?_).symm
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
          exact (Finset.mem_filter.mp hj).2
        · by_contra! hlt
          exact hi' (Finset.mem_map.mpr ⟨⟨i, hlt⟩, by simpa [e] using hi, rfl⟩)
      refine ⟨Finset.univ.filter (e · ∈ σ), Finset.univ.filter (e · ∈ τ),
        Finset.disjoint_filter.mpr fun j _ hj => Finset.disjoint_left.mp hd hj, ?_⟩
      rw [pseudomonomial, map_mul, map_prod, map_prod,
        key σ (restrictionMap n m m') fun i hi hmi => ?_,
        key τ (fun f => restrictionMap n m m' (1 - f)) fun i hi hmi => ?_, pseudomonomial]
      · congr 1
        · exact Finset.prod_congr rfl fun j _ => hX j
        · exact Finset.prod_congr rfl fun j _ => by rw [map_sub, map_one]; exact congrArg _ (hX j)
      · rw [map_sub, map_one, restrictionMap_X]
        simp [not_lt.mpr hmi, h0.2 i hi]
      · rw [restrictionMap_X]
        simp [not_lt.mpr hmi, not_lt.mpr (h0.1 i hi hmi)]

omit [DecidableEq ι] in
theorem wordMap_permMap (e : Equiv.Perm ι) (d : Finset ι) :
    wordMap (permMap e) d = d.map e.symm.toEmbedding := by
  ext i
  rw [mem_wordMap, permMap_X, evalWord_X_eq_one]
  simp

theorem wordMap_bitFlip (T d : Finset ι) : wordMap (bitFlip T) d = symmDiff d T := by
  ext i
  rw [mem_wordMap, bitFlip_X, Finset.mem_symmDiff]
  split_ifs with h
  · rw [map_sub, map_one, sub_eq_self, evalWord_X_eq_zero]
    simp [h]
  · rw [evalWord_X_eq_one]
    simp [h]

theorem wordMap_restrictionMap {n m m' : ℕ} (h : m ≤ m') (d : Finset (Fin m)) :
    wordMap (restrictionMap n m m') d = extendWord n m' d := by
  ext i
  rw [mem_wordMap, restrictionMap_X, extendWord, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  split_ifs with h1 h2
  · rw [evalWord_X_eq_one]
    have : ¬ m' ≤ i.1 := not_le.mpr (h1.trans_le h)
    simp only [this, or_false]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨j, hj, hji⟩ => by
      rwa [show (⟨i.1, h1⟩ : Fin m) = j from Fin.ext hji.symm]⟩
  · simp only [map_zero, zero_ne_one, false_iff, not_or, not_exists, not_and]
    exact ⟨fun j _ hj => h1 (hj ▸ j.2), not_le.mpr h2⟩
  · simp only [map_one, true_iff]
    exact Or.inr (not_lt.mp h2)

/-- **Theorem 2.13 (i) of arXiv:1612.06150.** `λ(J_C) = J_{λ(C)}`. -/
theorem image_neuralIdeal_permMap (e : Equiv.Perm ι) (C : Set (Finset ι)) :
    permMap e '' (neuralIdeal C : Set _) = neuralIdeal (permCode e C) := by
  rw [(preservesNeuralIdeals_permMap e).image_neuralIdeal]
  congr 2
  ext d
  rw [Set.mem_preimage, wordMap_permMap, permCode]
  constructor
  · exact fun h => ⟨_, h, by ext i; simp⟩
  · rintro ⟨c, hc, rfl⟩
    convert hc
    ext i; simp

/-- **Theorem 2.13 (ii) of arXiv:1612.06150**, for a set `T` of flipped bits: `δ_T(J_C)` is the
neural ideal of the words `c ∆ T`, `c ∈ C`. -/
theorem image_neuralIdeal_bitFlip (T : Finset ι) (C : Set (Finset ι)) :
    bitFlip T '' (neuralIdeal C : Set _) = neuralIdeal (bitFlipCode T C) := by
  rw [(preservesNeuralIdeals_bitFlip T).image_neuralIdeal]
  congr 2
  ext d
  rw [Set.mem_preimage, wordMap_bitFlip, bitFlipCode]
  constructor
  · exact fun h => ⟨_, h, symmDiff_symmDiff_cancel_right T d⟩
  · rintro ⟨c, hc, rfl⟩
    simpa using hc

/-- **Theorem 2.13 (iii) of arXiv:1612.06150.** `ω_{m,m'}(J_C)` is the neural ideal of the
restriction of `C` to `(m, m')`. -/
theorem image_neuralIdeal_restrictionMap {n m m' : ℕ} (h : m ≤ m') (h' : m' ≤ n)
    (C : Set (Finset (Fin n))) :
    restrictionMap n m m' '' (neuralIdeal C : Set _) = neuralIdeal (restrictCode m m' C) := by
  rw [(preservesNeuralIdeals_restrictionMap h h').image_neuralIdeal]
  congr 2
  ext d
  rw [Set.mem_preimage, wordMap_restrictionMap h]
  rfl

/-! ### The decomposition -/

/-- **Theorem 2.10 of arXiv:1612.06150.** A ring homomorphism from the polynomial ring in `n`
variables to the polynomial ring in `m` variables preserves neural ideals if and only if it is a
composition `ω ∘ λ ∘ δ` of a bit flipping map `δ`, a permutation `λ` of the variables and a
restriction map `ω`. In the source `m ≥ 1`. -/
theorem preservesNeuralIdeals_iff_exists_comp {n m : ℕ}
    {φ : MvPolynomial (Fin n) (ZMod 2) →+* MvPolynomial (Fin m) (ZMod 2)} :
    PreservesNeuralIdeals φ ↔ ∃ (m' : ℕ) (e : Equiv.Perm (Fin n)) (T : Finset (Fin n)),
      m ≤ m' ∧ m' ≤ n ∧
        φ = (restrictionMap n m m').comp ((permMap e).comp (bitFlip T)) := by
  constructor
  swap
  · rintro ⟨m', e, T, h, h', rfl⟩
    exact (preservesNeuralIdeals_restrictionMap h h').comp
      ((preservesNeuralIdeals_permMap e).comp (preservesNeuralIdeals_bitFlip T))
  intro hφ
  obtain ⟨V, hcard, hex, hV, -⟩ := hφ.exists_index
  have h2 : ∀ i j, j ∈ V i → V i = {j} := fun i j hj =>
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hj, fun k hk =>
      Finset.card_le_one.mp (hcard i) k hk j hj⟩
  -- label the variables by the variable or the constant that occurs in the image
  let k₁ : Fin n → Fin m ⊕ Bool := fun i =>
    if h : (V i).Nonempty then Sum.inl h.choose else Sum.inr (decide (i ∈ wordMap φ ∅))
  have hk₁ : ∀ i j, k₁ i = Sum.inl j ↔ j ∈ V i := by
    intro i j
    simp only [k₁]
    split_ifs with h
    · rw [Sum.inl.injEq]
      exact ⟨fun he => he ▸ h.choose_spec, fun hj => Finset.card_le_one.mp (hcard i) _
        h.choose_spec j hj⟩
    · simp only [false_iff]
      exact fun hj => h ⟨j, hj⟩
  let a : Bool → ℕ := fun b => (Finset.univ.filter fun i => k₁ i = Sum.inr b).card
  have hone : ∀ j, (Finset.univ.filter fun i => k₁ i = Sum.inl j).card = 1 := by
    intro j
    obtain ⟨i, hi, huniq⟩ := hex j
    refine Finset.card_eq_one.mpr ⟨i, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun i' hi' => ?_⟩⟩
    · simpa [hk₁] using hi
    · exact huniq i' ((hk₁ i' j).mp (Finset.mem_filter.mp hi').2)
  have hn : n = m + (a true + a false) := by
    have := Finset.card_eq_sum_card_fiberwise (f := k₁) (s := Finset.univ) (t := Finset.univ)
      fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Finset.sum_congr rfl fun j _ => hone j] at this
    simpa [a] using this
  set m' := m + a false with hm'
  let k₂ : Fin n → Fin m ⊕ Bool := fun i =>
    if h : i.1 < m then Sum.inl ⟨i.1, h⟩ else Sum.inr (decide (m' ≤ i.1))
  have hcount : ∀ l, (Finset.univ.filter fun i => k₁ i = l).card =
      (Finset.univ.filter fun i => k₂ i = l).card := by
    have hval : ∀ (p : Fin n → Prop) [DecidablePred p] (x y : ℕ), y ≤ n →
        (∀ i : Fin n, p i ↔ x ≤ i.1 ∧ i.1 < y) → (Finset.univ.filter p).card = y - x := by
      intro p _ x y hy hp
      rw [← Finset.card_map Fin.valEmbedding, ← Nat.card_Ico]
      congr 1
      ext i
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, hp,
        Fin.valEmbedding_apply, Finset.mem_Ico]
      exact ⟨by rintro ⟨i, h, rfl⟩; exact h, fun h => ⟨⟨i, by omega⟩, h, rfl⟩⟩
    rintro (j | b)
    · rw [hone, hval _ j.1 (j.1 + 1) (by omega) fun i => ?_, Nat.add_sub_cancel_left]
      have := j.2
      simp only [k₂]
      split_ifs with h
      · rw [Sum.inl.injEq, Fin.ext_iff]
        dsimp only
        omega
      · simp only [false_iff]
        omega
    · rcases b with _ | _
      · refine Eq.trans ?_ (hval _ m m' (by omega) fun i => ?_).symm
        · change a false = _
          omega
        simp only [k₂]
        split_ifs with h
        · simp only [false_iff]
          omega
        · simp only [Sum.inr.injEq, decide_eq_false_iff_not]
          omega
      · refine Eq.trans ?_ (hval _ m' n le_rfl fun i => ?_).symm
        · change a true = _
          omega
        · have := i.2
          simp only [k₂]
          split_ifs with h
          · simp only [false_iff]
            omega
          · simp only [Sum.inr.injEq, decide_eq_true_eq]
            omega
  let e : Equiv.Perm (Fin n) := Equiv.ofFiberEquiv (f := k₁) (g := k₂) fun l =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, hcount l])
  have he : ∀ i, k₂ (e i) = k₁ i := fun i => Equiv.ofFiberEquiv_map _ i
  refine ⟨m', e, Finset.univ.filter fun i => (V i).Nonempty ∧ i ∈ wordMap φ ∅, by omega, by omega,
    ringHom_ext fun i => ?_⟩
  rw [RingHom.comp_apply, RingHom.comp_apply, bitFlip_X]
  have hωe : restrictionMap n m m' (X (e i)) = Sum.elim X (fun b => if b then 1 else 0) (k₁ i) := by
    rw [← he, restrictionMap_X]
    simp only [k₂]
    split_ifs with h1 h2
    · rfl
    · simp [h2]
    · simp [not_lt.mp h2]
  have hVi := hV i
  rcases (V i).eq_empty_or_nonempty with h0 | ⟨j, hj⟩
  · have hk : k₁ i = Sum.inr (decide (i ∈ wordMap φ ∅)) := by simp [k₁, h0]
    rw [ite_eq_right (by simp [h0]), permMap_X, hωe, hk]
    rw [h0, pseudomonomial, Finset.prod_empty, Finset.prod_empty, one_mul] at hVi
    by_cases hi : i ∈ wordMap φ ∅
    · rw [ite_eq_left hi] at hVi
      simp [hi, hVi]
    · rw [ite_eq_right hi, sub_eq_self] at hVi
      simp [hi, hVi]
  · rw [h2 i j hj, pseudomonomial, Finset.prod_empty, one_mul, Finset.prod_singleton] at hVi
    rw [(hk₁ i j).mpr hj, Sum.elim_inl] at hωe
    by_cases hi : i ∈ wordMap φ ∅
    · rw [ite_eq_left hi] at hVi
      rw [ite_eq_left (by simpa [hi] using ⟨j, hj⟩), map_sub, map_one, map_sub, map_one, permMap_X,
        hωe, hVi]
    · rw [ite_eq_right hi] at hVi
      rw [ite_eq_right (by simp [hi]), permMap_X, hωe]
      exact sub_right_injective hVi

/-! ### Receptive fields -/

section Fields

variable {E : Type*} {X₀ : Set E}

omit [Fintype ι] [DecidableEq ι] in
/-- **Theorem 2.15 (i) of arXiv:1612.06150.** If `U` is a realization of `C`, then the permuted
family is a realization of `λ(C)`: the receptive field of the neuron `λ(i)` is `U_i`, that is, the
receptive field with index `i` is `U_{λ⁻¹(i)}`. -/
theorem fieldCode_permCode (e : Equiv.Perm ι) (U : ι → Set E) :
    fieldCode X₀ (fun i => U (e.symm i)) = permCode e (fieldCode X₀ U) := by
  ext c
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨c.map e.symm.toEmbedding, ⟨x, hx, fun i => by simp [h]⟩, by ext i; simp⟩
  · rintro ⟨c, ⟨x, hx, h⟩, rfl⟩
    exact ⟨x, hx, fun i => by simp [h]⟩

omit [Fintype ι] in
/-- **Theorem 2.15 (ii) of arXiv:1612.06150**, for a set `T` of flipped bits: complements of the
receptive fields `U_i`, `i ∈ T`, realize the code of the words `c ∆ T`. -/
theorem fieldCode_bitFlipCode (T : Finset ι) (U : ι → Set E) :
    fieldCode X₀ (fun i => if i ∈ T then X₀ \ U i else U i) = bitFlipCode T (fieldCode X₀ U) := by
  have key : ∀ x ∈ X₀, ∀ c : Finset ι, (∀ i, i ∈ c ↔ x ∈ if i ∈ T then X₀ \ U i else U i) ↔
      ∀ i, i ∈ symmDiff c T ↔ x ∈ U i := by
    refine fun x hx c => forall_congr' fun i => ?_
    rw [Finset.mem_symmDiff]
    by_cases hi : i ∈ T <;> simp [hi, hx]
    tauto
  ext c
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨_, ⟨x, hx, (key x hx c).mp h⟩, symmDiff_symmDiff_cancel_right T c⟩
  · rintro ⟨c, ⟨x, hx, h⟩, rfl⟩
    exact ⟨x, hx, (key x hx _).mpr fun i => by simpa using h i⟩

/-- The compatible region of `(m, m')`: the points of the stimulus space that lie in `U_i` for all
`i ≥ m'` and in no `U_i` with `m ≤ i < m'`. -/
def compatibleRegion {n : ℕ} (X₀ : Set E) (U : Fin n → Set E) (m m' : ℕ) : Set E :=
  {x | x ∈ X₀ ∧ (∀ i : Fin n, m' ≤ i.1 → x ∈ U i) ∧ ∀ i : Fin n, m ≤ i.1 → i.1 < m' → x ∉ U i}

/-- **Theorem 2.15 (iii) of arXiv:1612.06150.** The traces of the first `m` receptive fields on the
compatible region `X'` realize the restriction of the code to `(m, m')` in the stimulus space
`X'`. -/
theorem fieldCode_restrictCode {n m m' : ℕ} (h : m ≤ m') (h' : m' ≤ n) (U : Fin n → Set E) :
    fieldCode (compatibleRegion X₀ U m m')
      (fun i : Fin m => U (Fin.castLE (h.trans h') i) ∩ compatibleRegion X₀ U m m') =
        restrictCode m m' (fieldCode X₀ U) := by
  ext c
  simp only [restrictCode, fieldCode, Set.mem_ofPred_eq, extendWord, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, hc⟩
    refine ⟨x, hx.1, fun i => ⟨?_, fun hi => ?_⟩⟩
    · rintro (⟨j, hj, hji⟩ | hi)
      · have := ((hc j).mp hj).1
        rwa [show Fin.castLE (h.trans h') j = i from Fin.ext hji] at this
      · exact hx.2.1 i hi
    · by_cases him : i.1 < m
      · exact Or.inl ⟨⟨i.1, him⟩, (hc _).mpr ⟨hi, hx⟩, rfl⟩
      · by_contra hcon
        push Not at hcon
        exact hx.2.2 i (not_lt.mp him) hcon.2 hi
  · rintro ⟨x, hx, hc⟩
    have hxr : x ∈ compatibleRegion X₀ U m m' := by
      refine ⟨hx, fun i hi => (hc i).mp (Or.inr hi), fun i h1 h2 hi => ?_⟩
      rcases (hc i).mpr hi with ⟨j, -, hj⟩ | h3
      · have := j.2
        omega
      · omega
    refine ⟨x, hxr, fun j => ⟨fun hj => ⟨(hc _).mp (Or.inl ⟨j, hj, rfl⟩), hxr⟩, fun hj => ?_⟩⟩
    rcases (hc _).mpr hj.1 with ⟨k, hk, hkj⟩ | h3
    · rwa [show j = k from Fin.ext hkj.symm]
    · have := j.2
      simp only [Fin.val_castLE] at h3
      omega

/-- A code is convex if it is the code of convex open receptive fields in a subset of a Euclidean
space. -/
def IsConvexCode (C : Set (Finset ι)) : Prop :=
  ∃ (d : ℕ) (X₀ : Set (EuclideanSpace ℝ (Fin d))) (U : ι → Set (EuclideanSpace ℝ (Fin d))),
    (∀ i, IsOpen (U i) ∧ Convex ℝ (U i) ∧ U i ⊆ X₀) ∧ fieldCode X₀ U = C

omit [Fintype ι] [DecidableEq ι] in
/-- **Corollary 5.2 of arXiv:1612.06150, permutations.** Permutation maps send the neural ideals of
convex codes to neural ideals of convex codes, see `image_neuralIdeal_permMap`. -/
theorem IsConvexCode.permCode {C : Set (Finset ι)} (h : IsConvexCode C) (e : Equiv.Perm ι) :
    IsConvexCode (permCode e C) := by
  obtain ⟨d, X₀, U, hU, rfl⟩ := h
  exact ⟨d, X₀, _, fun i => hU (e.symm i), fieldCode_permCode e U⟩

/-- **Corollary 5.2 of arXiv:1612.06150, restrictions.** The restriction maps with `m = m'` send the
neural ideals of convex codes to neural ideals of convex codes, see
`image_neuralIdeal_restrictionMap`. -/
theorem IsConvexCode.restrictCode {n m : ℕ} (hm : m ≤ n) {C : Set (Finset (Fin n))}
    (h : IsConvexCode C) : IsConvexCode (restrictCode m m C) := by
  obtain ⟨d, X₀, U, hU, rfl⟩ := h
  refine ⟨d, compatibleRegion X₀ U m m, _, fun j => ?_, fieldCode_restrictCode le_rfl hm U⟩
  have : U (Fin.castLE (le_rfl.trans hm) j) ∩ compatibleRegion X₀ U m m =
      U (Fin.castLE (le_rfl.trans hm) j) ∩ ⋂ i : {i : Fin n // m ≤ i.1}, U i := by
    ext x
    simp only [compatibleRegion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
      Subtype.forall]
    exact ⟨fun h => ⟨h.1, h.2.2.1⟩, fun h => ⟨h.1, (hU _).2.2 h.1, h.2, fun i h1 h2 =>
      absurd h1 (not_le.mpr h2)⟩⟩
  refine ⟨?_, ?_, Set.inter_subset_right⟩
  · rw [this]
    exact (hU _).1.inter (isOpen_iInter_of_finite fun i => (hU i).1)
  · rw [this]
    exact (hU _).2.1.inter (convex_iInter fun i => (hU i).2.1)

end Fields

/-! ### Canonical forms -/

/-- For a pseudomonomial `f` in the image of `J_C` there is a pseudomonomial in `J_C` with
image `f`. -/
theorem PreservesNeuralIdeals.exists_pseudomonomial (h : PreservesNeuralIdeals φ)
    {C : Set (Finset ι)} {D : Set (Finset κ)}
    (hD : φ '' (neuralIdeal C : Set _) = neuralIdeal D) {f : MvPolynomial κ (ZMod 2)}
    (hf : IsPseudomonomial f) (hfD : f ∈ neuralIdeal D) :
    ∃ g ∈ neuralIdeal C, IsPseudomonomial g ∧ φ g = f := by
  classical
  obtain ⟨-, hpm⟩ := preservesNeuralIdeals_iff.mp h
  obtain ⟨V, hcard, hex, -, hword⟩ := h.exists_index
  have hD' : D = wordMap φ ⁻¹' C := neuralIdeal_injective
    (SetLike.coe_injective (hD.symm.trans (h.image_neuralIdeal C)))
  have h2 : ∀ i j, j ∈ V i → V i = {j} := fun i j hj =>
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hj, fun k hk =>
      Finset.card_le_one.mp (hcard i) k hk j hj⟩
  obtain ⟨σ, τ, hd, rfl⟩ := hf
  -- the variables with constant value one or zero at the words where `f` has the value one
  let σ' : Finset ι := Finset.univ.filter fun i => ∀ d, σ ⊆ d → Disjoint τ d → i ∈ wordMap φ d
  let τ' : Finset ι := Finset.univ.filter fun i => ∀ d, σ ⊆ d → Disjoint τ d → i ∉ wordMap φ d
  have hσ' : ∀ i, i ∈ σ' ↔ ∀ d, σ ⊆ d → Disjoint τ d → i ∈ wordMap φ d := by simp [σ']
  have hτ' : ∀ i, i ∈ τ' ↔ ∀ d, σ ⊆ d → Disjoint τ d → i ∉ wordMap φ d := by simp [τ']
  have hdisj : Disjoint σ' τ' := Finset.disjoint_left.mpr fun i hi hi' =>
    (hτ' i).mp hi' σ subset_rfl hd.symm ((hσ' i).mp hi σ subset_rfl hd.symm)
  -- a variable whose value is constant lies in one of the two sets
  have hconst : ∀ i (P : Prop), (∀ d, σ ⊆ d → Disjoint τ d → (i ∈ wordMap φ d ↔ P)) →
      ∀ c : Finset ι, σ' ⊆ c → Disjoint τ' c → (i ∈ c ↔ P) := by
    intro i P hP c h1 h3
    by_cases hp : P
    · simp only [hp, iff_true] at hP ⊢
      exact h1 ((hσ' i).mpr hP)
    · simp only [hp, iff_false] at hP ⊢
      exact Finset.disjoint_left.mp h3 ((hτ' i).mpr hP)
  have hval : ∀ d, σ' ⊆ wordMap φ d → Disjoint τ' (wordMap φ d) → σ ⊆ d ∧ Disjoint τ d := by
    intro d h1 h3
    constructor
    · intro j hj
      obtain ⟨i, hi, -⟩ := hex j
      have := hconst i (i ∉ wordMap φ ∅) (fun d' h4 _ => by
        rw [hword d', h2 i j hi, Finset.disjoint_singleton_left]
        simp [h4 hj]) _ h1 h3
      rw [hword d, h2 i j hi, Finset.disjoint_singleton_left] at this
      tauto
    · refine Finset.disjoint_left.mpr fun j hj => ?_
      obtain ⟨i, hi, -⟩ := hex j
      have := hconst i (i ∈ wordMap φ ∅) (fun d' _ h4 => by
        rw [hword d', h2 i j hi, Finset.disjoint_singleton_left]
        simp [Finset.disjoint_left.mp h4 hj]) _ h1 h3
      rw [hword d, h2 i j hi, Finset.disjoint_singleton_left] at this
      tauto
  refine ⟨pseudomonomial σ' τ', ?_, ⟨σ', τ', hdisj, rfl⟩, ?_⟩
  · refine (pseudomonomial_mem_neuralIdeal_iff hdisj).mpr fun c hc h1 h3 => ?_
    -- the word `c` is the image of a word `d`
    let d : Finset κ := Finset.univ.filter fun j => ∃ i, j ∈ V i ∧ ¬ (i ∈ c ↔ i ∈ wordMap φ ∅)
    have hcd : wordMap φ d = c := by
      ext i
      rcases (V i).eq_empty_or_nonempty with h0 | ⟨j, hj⟩
      · have := hconst i (i ∈ wordMap φ ∅) (fun d' _ _ => by
          rw [hword d', h0]
          simp) c h1 h3
        rw [hword d, h0]
        simp [this]
      · have hjd : j ∈ d ↔ ¬ (i ∈ c ↔ i ∈ wordMap φ ∅) := by
          simp only [d, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨i', hi', h4⟩ => ?_, fun h4 => ⟨i, hj, h4⟩⟩
          rwa [(hex j).unique hj hi']
        rw [hword d, h2 i j hj, Finset.disjoint_singleton_left, hjd]
        tauto
    rw [← hcd] at hc h1 h3
    obtain ⟨h4, h5⟩ := hval d h1 h3
    exact (pseudomonomial_mem_neuralIdeal_iff hd).mp hfD d (by rw [hD']; exact hc) h4 h5
  · have hml : φ (pseudomonomial σ' τ') ∈ multilinear κ := by
      rcases hpm _ ⟨σ', τ', hdisj, rfl⟩ with h0 | h0
      · exact h0.mem_multilinear
      · rw [h0]
        exact Submodule.zero_mem _
    rw [← sub_eq_zero]
    refine eq_zero_of_evalWord (Submodule.sub_mem _ hml (pseudomonomial_mem_multilinear hd))
      fun d => ?_
    have key : ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a - b = 0 := by decide
    rw [map_sub]
    refine key _ _ ?_
    rw [evalWord_map, evalWord_pseudomonomial_eq_one, evalWord_pseudomonomial_eq_one]
    exact ⟨fun ⟨h1, h3⟩ => hval d h1 h3, fun ⟨h1, h3⟩ => ⟨fun i hi => (hσ' i).mp hi d h1 h3,
      Finset.disjoint_left.mpr fun i hi => (hτ' i).mp hi d h1 h3⟩⟩

/-- **Theorem 2.17 of arXiv:1612.06150.** If `φ` preserves neural ideals and `φ(J_C) = J_D`, then
the canonical form of `J_D` is contained in the image of the canonical form of `J_C`. -/
theorem PreservesNeuralIdeals.canonicalForm_subset (h : PreservesNeuralIdeals φ)
    {C : Set (Finset ι)} {D : Set (Finset κ)}
    (hD : φ '' (neuralIdeal C : Set _) = neuralIdeal D) :
    canonicalForm D ⊆ φ '' canonicalForm C := by
  classical
  rintro f ⟨hfD, hf, hmin⟩
  obtain ⟨-, hpm⟩ := preservesNeuralIdeals_iff.mp h
  -- a preimage in `J_C` with the least number of factors
  let P : Finset (Finset ι × Finset ι) := Finset.univ.filter fun p => Disjoint p.1 p.2 ∧
    pseudomonomial p.1 p.2 ∈ neuralIdeal C ∧ φ (pseudomonomial p.1 p.2) = f
  have hP : P.Nonempty := by
    obtain ⟨g, hg, ⟨σ, τ, hd, rfl⟩, hgf⟩ := h.exists_pseudomonomial hD hf hfD
    exact ⟨(σ, τ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, hg, hgf⟩⟩
  obtain ⟨⟨σ, τ⟩, hp, hleast⟩ := P.exists_min_image (fun p => p.1.card + p.2.card) hP
  obtain ⟨-, hd, hg, hgf⟩ := Finset.mem_filter.mp hp
  refine ⟨_, ⟨hg, ⟨σ, τ, hd, rfl⟩, ?_⟩, hgf⟩
  rintro _ hg' ⟨σ', τ', hd', rfl⟩ hdvd
  have hdvd' : φ (pseudomonomial σ' τ') ∣ f := hgf ▸ map_dvd φ hdvd
  have hmem : φ (pseudomonomial σ' τ') ∈ neuralIdeal D := by
    rw [← SetLike.mem_coe, ← hD]
    exact ⟨_, hg', rfl⟩
  have he : φ (pseudomonomial σ' τ') = f := by
    refine hmin _ hmem ((hpm _ ⟨σ', τ', hd', rfl⟩).resolve_right fun h0 => ?_) hdvd'
    rw [h0, zero_dvd_iff] at hdvd'
    exact hf.ne_zero hdvd'
  have hle := hleast (σ', τ') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd', hg', he⟩)
  obtain ⟨h1, h2⟩ := (pseudomonomial_dvd_iff hd).mp hdvd
  have h3 : σ'.card ≤ σ.card := Finset.card_le_card h1
  have h4 : τ'.card ≤ τ.card := Finset.card_le_card h2
  change σ.card + τ.card ≤ σ'.card + τ'.card at hle
  have h5 : σ' = σ := Finset.eq_of_subset_of_card_le h1 (by omega)
  have h6 : τ' = τ := Finset.eq_of_subset_of_card_le h2 (by omega)
  rw [h5, h6]

/-- **Theorem 2.17 of arXiv:1612.06150, second part.** For the composition of a bit flipping map and
a permutation the canonical form of the image is the image of the canonical form. -/
theorem canonicalForm_permMap_comp_bitFlip (e : Equiv.Perm ι) (T : Finset ι)
    (C : Set (Finset ι)) :
    canonicalForm (permCode e (bitFlipCode T C)) =
      (permMap e).comp (bitFlip T) '' canonicalForm C := by
  have hD : (permMap e).comp (bitFlip T) '' (neuralIdeal C : Set _) =
      neuralIdeal (permCode e (bitFlipCode T C)) := by
    rw [RingHom.coe_comp, Set.image_comp, image_neuralIdeal_bitFlip, image_neuralIdeal_permMap]
  refine (((preservesNeuralIdeals_permMap e).comp
    (preservesNeuralIdeals_bitFlip T)).canonicalForm_subset hD).antisymm ?_
  -- the inverse homomorphism preserves neural ideals as well
  have hinv : ((bitFlip T).comp (permMap e.symm)).comp ((permMap e).comp (bitFlip T)) =
      RingHom.id _ := by
    have h1 : (permMap e.symm).comp (permMap e) = RingHom.id (MvPolynomial ι (ZMod 2)) :=
      ringHom_ext fun i => by simp [permMap_X]
    rw [RingHom.comp_assoc, ← RingHom.comp_assoc _ _ (permMap e.symm), h1, RingHom.id_comp,
      bitFlip_comp_bitFlip]
  have hinv' : ((permMap e).comp (bitFlip T)).comp ((bitFlip T).comp (permMap e.symm)) =
      RingHom.id _ := by
    have h1 : (permMap e).comp (permMap e.symm) = RingHom.id (MvPolynomial ι (ZMod 2)) :=
      ringHom_ext fun i => by simp [permMap_X]
    rw [RingHom.comp_assoc, ← RingHom.comp_assoc _ _ (bitFlip T), bitFlip_comp_bitFlip,
      RingHom.id_comp, h1]
  have hC : (bitFlip T).comp (permMap e.symm) ''
      (neuralIdeal (permCode e (bitFlipCode T C)) : Set _) = neuralIdeal C := by
    rw [← hD, ← Set.image_comp, ← RingHom.coe_comp, hinv, RingHom.coe_id, Set.image_id]
  have hsub := ((preservesNeuralIdeals_bitFlip T).comp
    (preservesNeuralIdeals_permMap e.symm)).canonicalForm_subset hC
  rw [← Set.image_subset_image_iff (f := (permMap e).comp (bitFlip T))] at hsub
  · refine hsub.trans ?_
    rw [← Set.image_comp, ← RingHom.coe_comp, hinv', RingHom.coe_id, Set.image_id]
  · refine Function.LeftInverse.injective (g := (bitFlip T).comp (permMap e.symm)) fun f => ?_
    exact congrArg (fun g : MvPolynomial ι (ZMod 2) →+* _ => g f) hinv

end TopComb.NeuralIdeal
