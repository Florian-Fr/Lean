module

public import TopComb.Cohomology.ElementaryCharacters
public import TopComb.ClassifyingSpaces.CyclicPeriodicity.PowerRings
public import TopComb.Index.FadellHusseini.Linear

/-!
# The class of a product of characters

Let `p` be a prime, `C = ℤ/p`, and let `c ∈ H^d(BC; 𝔽_p)`, where `d = 1` for `p = 2` and `d = 2`
for odd `p`. For homomorphisms `χ, χ' : G → C` the pullbacks along classifying maps satisfy
`(B(χ χ'))^* c = (Bχ)^* c + (Bχ')^* c`. In degree two the multiplication `C × C → C` could a
priori contribute a multiple of the product `s × s` of degree-one classes; it is invariant under the
exchange of the two factors, which changes the sign of `s × s`.

* `TopComb.BorelDimension.classMap_mul`: the additivity;
* `TopComb.BorelDimension.classMap_prod`: the class of a product `∏ χᵢ ^ mᵢ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TauCeti AlgebraicTopology
open scoped TensorProduct

namespace TopComb.BorelDimension

variable {p : ℕ} [Fact p.Prime]

local notation "Cₚ" => Multiplicative (ZMod p)

/-- The pullback `(Bφ)^*` on cohomology with coefficients in `𝔽_p`. -/
abbrev classMap (p : ℕ) {G H : Type} [Group G] [Group H] (φ : G →* H) (n : ℕ) :
    CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace H)) n →ₗ[ZMod p]
      CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace G)) n :=
  cohomologyMap (TopCat.ofHom φ.classifyingSpaceMap) n

theorem classMap_comp {G H K : Type} [Group G] [Group H] [Group K] (ψ : H →* K) (φ : G →* H)
    (n : ℕ) (c : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace K)) n) :
    classMap p (ψ.comp φ) n c = classMap p φ n (classMap p ψ n c) :=
  FadellHusseini.pb_classifyingSpaceMap_comp ψ φ n c

theorem classMap_id {G : Type} [Group G] (n : ℕ)
    (c : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace G)) n) :
    classMap p (MonoidHom.id G) n c = c :=
  FadellHusseini.pb_classifyingSpaceMap_id n c

theorem classMap_one {G H : Type} [Group G] [Group H] {n : ℕ} (hn : n ≠ 0)
    (c : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace H)) n) :
    classMap p (1 : G →* H) n c = 0 :=
  FadellHusseini.singularCohomologyMap_classifyingSpaceMap_one (ZMod p) hn c

/-- Every class of degree two on `B(C × C)` has the form
`pr₁^* a + pr₂^* b + λ pr₁^* s ⌣ pr₂^* s`. -/
theorem exists_degree_two {s : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace Cₚ)) 1}
    (hs : s ≠ 0)
    (x : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace (Cₚ × Cₚ))) 2) :
    ∃ (a b : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace Cₚ)) 2) (l : ZMod p),
      x = classMap p (MonoidHom.fst Cₚ Cₚ) 2 a + classMap p (MonoidHom.snd Cₚ Cₚ) 2 b +
        l • cohomologyCup (n := 2) rfl (classMap p (MonoidHom.fst Cₚ Cₚ) 1 s)
          (classMap p (MonoidHom.snd Cₚ Cₚ) 1 s) := by
  let B := TopCat.of (classifyingSpace Cₚ)
  let g : TopCat.of (classifyingSpace (Cₚ × Cₚ)) ⟶ B ⊗ B :=
    TopCat.ofHom (classifyingSpaceProdMap Cₚ Cₚ)
  have hf (n) (a : CohomologyGroup (ZMod p) B n) :
      cohomologyMap g n (cohomologyMap (fst B B) n a) = classMap p (MonoidHom.fst Cₚ Cₚ) n a := by
    rw [← cohomologyMap_comp]
    congr 2
    ext x
    change (classifyingSpaceProdMap Cₚ Cₚ x).1 = _
    rw [classifyingSpaceProdMap_apply]
    rfl
  have hg (n) (a : CohomologyGroup (ZMod p) B n) :
      cohomologyMap g n (cohomologyMap (snd B B) n a) = classMap p (MonoidHom.snd Cₚ Cₚ) n a := by
    rw [← cohomologyMap_comp]
    congr 2
    ext x
    change (classifyingSpaceProdMap Cₚ Cₚ x).2 = _
    rw [classifyingSpaceProdMap_apply]
    rfl
  obtain ⟨y, rfl⟩ := (FadellHusseini.bijective_pb_classifyingSpaceProdMap (ZMod p) (C := Cₚ) 2).2 x
  obtain ⟨t, rfl⟩ := (Volovikov.bijective_kunnethCup (ZMod p) B B
    (Volovikov.finite_singularHomology_classifyingSpace (ZMod p) Cₚ) 2).2 y
  let x₀ := classifyingSpaceBasepoint Cₚ
  have key (t) : ∃ (a b : CohomologyGroup (ZMod p) B 2) (l : ZMod p),
      Volovikov.kunnethCup (ZMod p) B B 2 t = cohomologyMap (fst B B) 2 a +
        cohomologyMap (snd B B) 2 b + l • cohomologyCup (n := 2) rfl
          (cohomologyMap (fst B B) 1 s) (cohomologyMap (snd B B) 1 s) := by
    have hadd (u v : CohomologyGroup (ZMod p) (B ⊗ B) 2)
        (hu : ∃ (a b : CohomologyGroup (ZMod p) B 2) (l : ZMod p),
          u = cohomologyMap (fst B B) 2 a + cohomologyMap (snd B B) 2 b + l • cohomologyCup
            (n := 2) rfl (cohomologyMap (fst B B) 1 s) (cohomologyMap (snd B B) 1 s))
        (hv : ∃ (a b : CohomologyGroup (ZMod p) B 2) (l : ZMod p),
          v = cohomologyMap (fst B B) 2 a + cohomologyMap (snd B B) 2 b + l • cohomologyCup
            (n := 2) rfl (cohomologyMap (fst B B) 1 s) (cohomologyMap (snd B B) 1 s)) :
        ∃ (a b : CohomologyGroup (ZMod p) B 2) (l : ZMod p),
          u + v = cohomologyMap (fst B B) 2 a + cohomologyMap (snd B B) 2 b + l • cohomologyCup
            (n := 2) rfl (cohomologyMap (fst B B) 1 s) (cohomologyMap (snd B B) 1 s) := by
      obtain ⟨a, b, l, rfl⟩ := hu
      obtain ⟨a', b', l', rfl⟩ := hv
      exact ⟨a + a', b + b', l + l', by rw [map_add, map_add, add_smul]; abel⟩
    induction t using DirectSum.induction_on with
    | zero => exact ⟨0, 0, 0, by simp⟩
    | add t t' ht ht' => rw [map_add]; exact hadd _ _ ht ht'
    | of pq t =>
      obtain ⟨⟨i, j⟩, h⟩ := pq
      induction t using TensorProduct.inductionOn with
      | add t t' ht ht' => rw [map_add, map_add]; exact hadd _ _ ht ht'
      | tmul u v =>
        have hlof := Volovikov.kunnethCup_lof (ZMod p) B B i j h u v
        rw [DirectSum.lof_eq_of] at hlof
        rw [hlof]
        rcases i with _ | _ | _ | i
        · obtain rfl : j = 2 := by omega
          rw [eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne (X := B) x₀ u, map_smul,
            singularCohomologyMap_singularCohomologyZeroOne, LinearMap.map_smul₂,
            TopCat.singularCup_singularCohomologyZeroOne_left]
          refine ⟨0, singularCohomologyZeroEval (X := B) x₀ u • v, 0, ?_⟩
          rw [map_zero, map_smul, zero_add, zero_smul, add_zero]
          rfl
        · obtain rfl : j = 1 := by omega
          obtain ⟨c, rfl⟩ := CyclicCohomologyRing.exists_smul_eq_of_ne_zero p hs u
          obtain ⟨d, rfl⟩ := CyclicCohomologyRing.exists_smul_eq_of_ne_zero p hs v
          refine ⟨0, 0, c * d, ?_⟩
          change cohomologyCup (p := 1) (q := 1) (n := 2) rfl (cohomologyMap (fst B B) 1 (c • s))
            (cohomologyMap (snd B B) 1 (d • s)) = _
          rw [map_zero, map_zero, zero_add, zero_add, map_smul, map_smul, map_smul,
            LinearMap.smul_apply, map_smul, smul_smul]
        · obtain rfl : j = 0 := by omega
          rw [eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne (X := B) x₀ v, map_smul,
            singularCohomologyMap_singularCohomologyZeroOne, map_smul,
            TopCat.singularCup_singularCohomologyZeroOne_right]
          refine ⟨singularCohomologyZeroEval (X := B) x₀ v • u, 0, 0, ?_⟩
          rw [map_zero, map_smul, zero_smul, add_zero, add_zero]
          rfl
        · omega
  obtain ⟨a, b, l, h⟩ := key t
  refine ⟨a, b, l, ?_⟩
  rw [h]
  change cohomologyMap g 2 _ = _
  rw [map_add, map_add, map_smul, hf, hg, cohomologyMap_cup, hf, hg]

/-- The multiplication `C × C → C` on classes of degree two, for odd `p`. -/
theorem classMap_two_fst_snd (hp : p ≠ 2)
    (c : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace Cₚ)) 2) :
    classMap p (MonoidHom.fst Cₚ Cₚ * MonoidHom.snd Cₚ Cₚ) 2 c =
      classMap p (MonoidHom.fst Cₚ Cₚ) 2 c + classMap p (MonoidHom.snd Cₚ Cₚ) 2 c := by
  have : Nontrivial (CyclicCohomologyRing.Coh p 1) :=
    Module.nontrivial_of_finrank_pos (R := ZMod p) (by
      rw [CyclicCohomologyRing.finrank_coh]; exact one_pos)
  obtain ⟨s, hs⟩ := exists_ne (0 : CyclicCohomologyRing.Coh p 1)
  obtain ⟨a, b, l, h⟩ := exists_degree_two (p := p) hs
    (classMap p (MonoidHom.fst Cₚ Cₚ * MonoidHom.snd Cₚ Cₚ) 2 c)
  have h1 : (MonoidHom.fst Cₚ Cₚ).comp (MonoidHom.inl Cₚ Cₚ) = MonoidHom.id Cₚ := by ext; simp
  have h2 : (MonoidHom.snd Cₚ Cₚ).comp (MonoidHom.inl Cₚ Cₚ) = 1 := by ext; simp
  have h3 : (MonoidHom.fst Cₚ Cₚ * MonoidHom.snd Cₚ Cₚ).comp (MonoidHom.inl Cₚ Cₚ) =
    MonoidHom.id Cₚ := by ext; simp
  have h4 : (MonoidHom.fst Cₚ Cₚ).comp (MonoidHom.inr Cₚ Cₚ) = 1 := by ext; simp
  have h5 : (MonoidHom.snd Cₚ Cₚ).comp (MonoidHom.inr Cₚ Cₚ) = MonoidHom.id Cₚ := by ext; simp
  have h6 : (MonoidHom.fst Cₚ Cₚ * MonoidHom.snd Cₚ Cₚ).comp (MonoidHom.inr Cₚ Cₚ) =
    MonoidHom.id Cₚ := by ext; simp
  have key (φ : Cₚ →* Cₚ × Cₚ) := congrArg (classMap p φ 2) h
  simp only [map_add, map_smul, classMap, cohomologyMap_cup] at key
  simp only [← classMap_comp] at key
  have ha : a = c := by
    have k := key (MonoidHom.inl Cₚ Cₚ)
    rw [h1, h2, h3, classMap_id, classMap_id, classMap_one two_ne_zero, classMap_one one_ne_zero,
      map_zero, smul_zero, add_zero, add_zero] at k
    exact k.symm
  have hb : b = c := by
    have k := key (MonoidHom.inr Cₚ Cₚ)
    rw [h4, h5, h6, classMap_id, classMap_id, classMap_one two_ne_zero, classMap_one one_ne_zero,
      map_zero, LinearMap.zero_apply, smul_zero, add_zero, zero_add] at k
    exact k.symm
  subst ha hb
  let σ : Cₚ × Cₚ →* Cₚ × Cₚ := (MonoidHom.snd Cₚ Cₚ).prod (MonoidHom.fst Cₚ Cₚ)
  have e1 : (MonoidHom.fst Cₚ Cₚ).comp σ = MonoidHom.snd Cₚ Cₚ := rfl
  have e2 : (MonoidHom.snd Cₚ Cₚ).comp σ = MonoidHom.fst Cₚ Cₚ := rfl
  have e3 : (MonoidHom.fst Cₚ Cₚ * MonoidHom.snd Cₚ Cₚ).comp σ =
    MonoidHom.fst Cₚ Cₚ * MonoidHom.snd Cₚ Cₚ := MonoidHom.ext fun x ↦ mul_comm x.2 x.1
  have k := congrArg (classMap p σ 2) h
  simp only [map_add, map_smul, classMap, cohomologyMap_cup] at k
  simp only [← classMap_comp, e1, e2, e3] at k
  rw [cohomologyCup_comm (p := 1) (q := 1) (n := 2) rfl rfl, h] at k
  set u := cohomologyCup (n := 2) rfl (classMap p (MonoidHom.fst Cₚ Cₚ) 1 s)
    (classMap p (MonoidHom.snd Cₚ Cₚ) 1 s)
  have hu : l • u = 0 := by
    rw [mul_one, pow_one, neg_one_smul, smul_neg,
      add_comm (classMap p (MonoidHom.snd Cₚ Cₚ) 2 _), add_right_inj, eq_neg_iff_add_eq_zero,
      ← two_smul (ZMod p)] at k
    refine (smul_eq_zero.1 k).resolve_left fun h0 ↦ hp ?_
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h0)
    exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this
  rw [h, hu, add_zero]

/-- **The class of a product of two characters is the sum of the classes**, in the degree of the
polynomial generator. -/
theorem classMap_mul {G : Type} [Group G] {d : ℕ} (hd : (p = 2 ∧ d = 1) ∨ (p ≠ 2 ∧ d = 2))
    (χ χ' : G →* Cₚ) (c : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace Cₚ)) d) :
    classMap p (χ * χ') d c = classMap p χ d c + classMap p χ' d c := by
  obtain ⟨_, rfl⟩ | ⟨hp, rfl⟩ := hd
  · exact FadellHusseini.pb_classifyingSpaceMap_mul χ χ' c
  have e : χ * χ' = (MonoidHom.fst Cₚ Cₚ * MonoidHom.snd Cₚ Cₚ).comp (χ.prod χ') := by
    ext; simp
  have e1 : χ = (MonoidHom.fst Cₚ Cₚ).comp (χ.prod χ') := by ext; simp
  have e2 : χ' = (MonoidHom.snd Cₚ Cₚ).comp (χ.prod χ') := by ext; simp
  rw [e, classMap_comp, classMap_two_fst_snd hp, map_add, ← classMap_comp, ← classMap_comp,
    ← e1, ← e2]

theorem periodicityDegree_cases (p : ℕ) :
    (p = 2 ∧ Volovikov.periodicityDegree p = 1) ∨ (p ≠ 2 ∧ Volovikov.periodicityDegree p = 2) := by
  unfold Volovikov.periodicityDegree
  split <;> simp_all

/-- The class of a power of a character. -/
theorem classMap_pow {G : Type} [Group G] {d : ℕ} (hd : (p = 2 ∧ d = 1) ∨ (p ≠ 2 ∧ d = 2))
    (χ : G →* Cₚ) (m : ℕ) (c : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace Cₚ)) d) :
    classMap p (χ ^ m) d c = (m : ZMod p) • classMap p χ d c := by
  induction m with
  | zero => rw [pow_zero, Nat.cast_zero, zero_smul, classMap_one (by omega)]
  | succ m ih => rw [pow_succ, classMap_mul hd, ih, Nat.cast_succ, add_smul, one_smul]

/-- The class of a product of powers of characters. -/
theorem classMap_prod {G : Type} {ι : Type*} [Group G] {d : ℕ}
    (hd : (p = 2 ∧ d = 1) ∨ (p ≠ 2 ∧ d = 2)) (A : Finset ι) (χ : ι → G →* Cₚ) (m : ι → ℕ)
    (c : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace Cₚ)) d) :
    classMap p (∏ i ∈ A, χ i ^ m i) d c = ∑ i ∈ A, (m i : ZMod p) • classMap p (χ i) d c := by
  classical
  induction A using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, classMap_one (by omega)]
  | insert a A ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, classMap_mul hd, ih,
      classMap_pow hd]

end TopComb.BorelDimension
