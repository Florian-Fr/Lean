module

public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Data.ZMod.Basic
public import TopComb.Algebra.ChainSubcomplex

/-!
# Chapter 5, Section 1: Long and short exact sequences

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 5.1, pp. 77–82: Definitions 5.1, 5.2, 5.4,
5.5 and 5.6, Proposition 5.3 and Theorem 5.7.

A chain complex of modules over a commutative ring `R` is an object of
`ChainComplex (ModuleCat R) ℤ`, and `C.d i j` is its differential from degree `i` to degree `j`,
which is zero if `i ≠ j + 1`. A short exact sequence is a `ShortComplex` with the property
`ShortComplex.ShortExact`; the zero modules at its ends are not written. The class of a cycle `z` in
the homology is `moduleCatKerHomologyClass _ z`. -/

@[expose] public section

open CategoryTheory HomologicalComplex Limits TopComb

universe v u

namespace CombinatorialAlgebraicTopology

variable {R : Type u} [CommRing R]

/-! ### Subcomplexes and the connecting homomorphism -/

section Subcomplex

variable (B : ChainComplex (ModuleCat.{v} R) ℤ) (A : ∀ n, Submodule R (B.X n))
  (hA : ∀ i j, A i ≤ (A j).comap (B.d i j).hom)

/-- **Definition 5.1** (pp. 77–78): submodules `A n` of the modules of a chain complex `B` such that
the differentials map `A (n + 1)` into `A n` are compatible with all differentials `B.d i j`. They
form the subcomplex `chainSubcomplex B A hA`, whose differential is the restriction of the
differential of `B`, and the quotients `B n / A n` form the quotient complex `chainQuotient B A hA`,
whose differential sends the class of `b` to the class of the differential of `b`. The inclusions
and the projections are chain maps. -/
theorem definition_5_1 :
    ((∀ n, A (n + 1) ≤ (A n).comap (B.d (n + 1) n).hom) → ∀ i j, A i ≤ (A j).comap (B.d i j).hom) ∧
    (∀ n, (chainSubcomplex B A hA).X n = ModuleCat.of R (A n) ∧
      (chainQuotient B A hA).X n = ModuleCat.of R (B.X n ⧸ A n)) ∧
    (∀ (i j : ℤ) (a : A i), ((chainSubcomplex B A hA).d i j a : A j) =
      ⟨B.d i j a, hA i j a.2⟩) ∧
    (∀ (i j : ℤ) (b : B.X i), (chainQuotient B A hA).d i j ((A i).mkQ b) = (A j).mkQ (B.d i j b)) ∧
    (∀ (n : ℤ) (a : A n), (chainSubcomplexι B A hA).f n a = (a : B.X n)) ∧
    ∀ (n : ℤ) (b : B.X n), (chainQuotientπ B A hA).f n b = (A n).mkQ b := by
  refine ⟨fun h i j => ?_, fun _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩
  by_cases hij : j + 1 = i
  · subst hij
    exact h j
  · intro x _
    rw [B.shape i j hij]
    exact (A j).zero_mem

/-- **Definition 5.2** (p. 78): the connecting homomorphism from the homology of the quotient
complex in degree `n + 1` to the homology of the subcomplex in degree `n`. The cycles of the
quotient complex are the classes of the elements `b` whose differential lies in the subcomplex, and
the connecting homomorphism sends the homology class of such a cycle to the homology class of the
differential of `b`. -/
theorem definition_5_2 (n : ℤ) :
    (∀ b : B.X (n + 1), (chainQuotientπ B A hA).f (n + 1) b ∈
      LinearMap.ker ((chainQuotient B A hA).d (n + 1) n).hom ↔ B.d (n + 1) n b ∈ A n) ∧
    ∀ (b : B.X (n + 1)) (hb : B.d (n + 1) n b ∈ A n)
      (h₁ : (chainQuotientπ B A hA).f (n + 1) b ∈
        LinearMap.ker ((chainQuotient B A hA).d (n + 1) n).hom)
      (h₂ : (⟨B.d (n + 1) n b, hb⟩ : A n) ∈
        LinearMap.ker ((chainSubcomplex B A hA).d n (n - 1)).hom),
      (chainSubcomplexShortComplex_shortExact B A hA).δ (n + 1) n rfl
          ((chainQuotient B A hA).moduleCatKerHomologyClass
            ((ComplexShape.down ℤ).next_eq' rfl) ⟨_, h₁⟩) =
        (chainSubcomplex B A hA).moduleCatKerHomologyClass (ChainComplex.next ℤ n) ⟨_, h₂⟩ :=
  ⟨fun _ => Submodule.Quotient.mk_eq_zero (A n), fun b hb _ _ =>
    chainSubcomplex_δ (c := ComplexShape.down ℤ) (hij := rfl) (ChainComplex.next ℤ n) b hb⟩

variable {B A hA} {B' : ChainComplex (ModuleCat.{v} R) ℤ} {A' : ∀ n, Submodule R (B'.X n)}
  {hA' : ∀ i j, A' i ≤ (A' j).comap (B'.d i j).hom}

/-- **Proposition 5.3** (p. 79), (5.1): a chain map `φ` from `B` to `B'` that maps the subcomplex
`A` into the subcomplex `A'` induces chain maps of the subcomplexes and of the quotient complexes,
and the induced maps of the homology groups commute with the connecting homomorphisms. -/
theorem proposition_5_3 (φ : B ⟶ B') (hφ : ∀ n, A n ≤ (A' n).comap (φ.f n).hom) :
    ∃ (α : chainSubcomplex B A hA ⟶ chainSubcomplex B' A' hA')
      (γ : chainQuotient B A hA ⟶ chainQuotient B' A' hA'),
      (∀ (n : ℤ) (a : A n), (α.f n a : A' n) = ⟨φ.f n a, hφ n a.2⟩) ∧
      (∀ (n : ℤ) (b : B.X n), γ.f n ((A n).mkQ b) = (A' n).mkQ (φ.f n b)) ∧
      ∀ n : ℤ, (chainSubcomplexShortComplex_shortExact B A hA).δ (n + 1) n rfl ≫ homologyMap α n =
        homologyMap γ (n + 1) ≫
          (chainSubcomplexShortComplex_shortExact B' A' hA').δ (n + 1) n rfl :=
  ⟨(chainSubcomplexShortComplexMap (hA := hA) (hA' := hA') φ hφ).τ₁,
    (chainSubcomplexShortComplexMap (hA := hA) (hA' := hA') φ hφ).τ₃, fun _ _ => rfl,
    fun _ _ => rfl, fun n => HomologicalComplex.HomologySequence.δ_naturality
      (chainSubcomplexShortComplexMap (hA := hA) (hA' := hA') φ hφ) _ _ (n + 1) n rfl⟩

end Subcomplex

/-! ### Exact sequences -/

/-- **Definition 5.4 (1)** (p. 80): a chain complex of modules is exact in degree `n` if and only if
the kernel of the differential from degree `n` is the image of the differential to degree `n`, and
this holds if and only if its homology in degree `n` is zero. The complex is an exact sequence if
this holds for all `n`. -/
theorem definition_5_4_1 (C : ChainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) :
    (C.ExactAt n ↔ LinearMap.ker (C.d n (n - 1)).hom = LinearMap.range (C.d (n + 1) n).hom) ∧
    (C.ExactAt n ↔ Subsingleton (C.homology n)) := by
  constructor
  · rw [C.exactAt_iff' (n + 1) n (n - 1) (ChainComplex.prev ℤ n) (ChainComplex.next ℤ n),
      ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact eq_comm
  · rw [exactAt_iff_isZero_homology]
    exact ModuleCat.isZero_iff_subsingleton

/-- **Definition 5.4 (2)** (p. 80): a sequence of chain complexes and chain maps, in which the
composites of consecutive maps are zero, is exact at a term if and only if it is exact there in
every degree `d`, that is, if the kernel of the map from this term is the image of the map to it in
every degree. -/
theorem definition_5_4_2 (S : ShortComplex (ChainComplex (ModuleCat.{v} R) ℤ)) :
    S.Exact ↔ ∀ d, LinearMap.range (S.f.f d).hom = LinearMap.ker (S.g.f d).hom := by
  rw [exact_iff_degreewise_exact]
  exact forall_congr' fun d => ShortComplex.moduleCat_exact_iff_range_eq_ker _

/-- **Definition 5.4 (3)** (p. 80): a map between two sequences of objects of an additive category,
for example of modules or of chain complexes, is a family of maps of the terms that commutes with
the maps of the sequences. -/
theorem definition_5_4_3 {𝒜 : Type*} [Category 𝒜] [Preadditive 𝒜] (A B : ChainComplex 𝒜 ℤ) :
    (∀ (φ : A ⟶ B) (n : ℤ), φ.f (n + 1) ≫ B.d (n + 1) n = A.d (n + 1) n ≫ φ.f n) ∧
    ∀ f : ∀ n, A.X n ⟶ B.X n, (∀ n, f (n + 1) ≫ B.d (n + 1) n = A.d (n + 1) n ≫ f n) →
      ∃! φ : A ⟶ B, ∀ n, φ.f n = f n := by
  refine ⟨fun φ n => φ.comm _ _, fun f hf => ⟨⟨f, ?_⟩, fun n => rfl, fun ψ hψ => ?_⟩⟩
  · rintro i j (rfl : j + 1 = i)
    exact hf j
  · ext1 n
    exact hψ n

/-- **Definition 5.5** (p. 80) with (5.2) and the description on p. 81: a sequence
`0 → A → B → C → 0` of modules is a short exact sequence if and only if the map `i` from `A` to `B`
is injective, the map `p` from `B` to `C` is surjective, and the image of `i` is the kernel of `p`.
A sequence of chain complexes is a short exact sequence if and only if it is one in every degree. -/
theorem definition_5_5 :
    (∀ S : ShortComplex (ModuleCat.{v} R), S.ShortExact ↔
      Function.Injective S.f ∧ Function.Surjective S.g ∧
        LinearMap.range S.f.hom = LinearMap.ker S.g.hom) ∧
    ∀ S : ShortComplex (ChainComplex (ModuleCat.{v} R) ℤ), S.ShortExact ↔
      ∀ d, Function.Injective (S.f.f d) ∧ Function.Surjective (S.g.f d) ∧
        LinearMap.range (S.f.f d).hom = LinearMap.ker (S.g.f d).hom := by
  have h : ∀ S : ShortComplex (ModuleCat.{v} R), S.ShortExact ↔
      Function.Injective S.f ∧ Function.Surjective S.g ∧
        LinearMap.range S.f.hom = LinearMap.ker S.g.hom := fun S =>
    ⟨fun hS => ⟨hS.moduleCat_injective_f, hS.moduleCat_surjective_g,
      hS.exact.moduleCat_range_eq_ker⟩, fun ⟨h₁, h₂, h₃⟩ =>
      { exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).2 h₃
        mono_f := (ModuleCat.mono_iff_injective _).2 h₁
        epi_g := (ModuleCat.epi_iff_surjective _).2 h₂ }⟩
  exact ⟨h, fun S => (shortExact_iff_degreewise_shortExact S).trans (forall_congr' fun d => h _)⟩

/-- **The sequences (5.3)** (p. 81): a submodule and the quotient module, and likewise a subcomplex
and the quotient complex, give a short exact sequence. Conversely, in a short exact sequence the
module `A` is isomorphic to its image in `B`, and `C` is isomorphic to the quotient of `B` by this
image, compatibly with the maps. -/
theorem display_5_3 :
    (∀ (M : ModuleCat.{v} R) (N : Submodule R M), (ShortComplex.mk (ModuleCat.ofHom N.subtype)
      (ModuleCat.ofHom N.mkQ) (by ext x; simp)).ShortExact) ∧
    (∀ (B : ChainComplex (ModuleCat.{v} R) ℤ) (A : ∀ n, Submodule R (B.X n))
      (hA : ∀ i j, A i ≤ (A j).comap (B.d i j).hom),
      (ShortComplex.mk (chainSubcomplexι B A hA) (chainQuotientπ B A hA)
        (chainSubcomplexShortComplex B A hA).zero).ShortExact) ∧
    ∀ S : ShortComplex (ModuleCat.{v} R), S.ShortExact →
      ∃ (α : S.X₁ ≃ₗ[R] LinearMap.range S.f.hom) (γ : S.X₃ ≃ₗ[R] S.X₂ ⧸ LinearMap.range S.f.hom),
        (∀ a, (α a : S.X₂) = S.f a) ∧ ∀ b, γ (S.g b) = Submodule.Quotient.mk b := by
  refine ⟨fun M N => (definition_5_5.1 _).2 ⟨N.injective_subtype, N.mkQ_surjective, ?_⟩,
    fun B A hA => chainSubcomplexShortComplex_shortExact B A hA, fun S hS => ?_⟩
  · exact (N.range_subtype).trans N.ker_mkQ.symm
  · obtain ⟨h₁, h₂, h₃⟩ := (definition_5_5.1 S).1 hS
    let γ : (S.X₂ ⧸ LinearMap.range S.f.hom) ≃ₗ[R] S.X₃ :=
      (Submodule.quotEquivOfEq _ _ h₃).trans (S.g.hom.quotKerEquivOfSurjective h₂)
    exact ⟨LinearEquiv.ofInjective S.f.hom h₁, γ.symm, fun _ => rfl, fun b =>
      (LinearEquiv.symm_apply_eq γ).2 rfl⟩

/-- **The example on p. 79**: the group `ℤ` is not isomorphic to the direct sum of `2ℤ` and of the
quotient `ℤ / 2ℤ`. -/
theorem section_5_1_example :
    IsEmpty (ℤ ≃+ AddSubgroup.zmultiples (2 : ℤ) × (ℤ ⧸ AddSubgroup.zmultiples (2 : ℤ))) := by
  refine ⟨fun e => ?_⟩
  let q : ℤ ⧸ AddSubgroup.zmultiples (2 : ℤ) := QuotientAddGroup.mk 1
  have hq : q ≠ 0 := fun h => by
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h)
    rw [smul_eq_mul] at hm
    omega
  have hq2 : q + q = 0 := (QuotientAddGroup.eq_zero_iff ((1 : ℤ) + 1)).2
    (AddSubgroup.mem_zmultiples (2 : ℤ))
  have h : e.symm (0, q) + e.symm (0, q) = 0 := by
    rw [← map_add, Prod.mk_add_mk, add_zero, hq2]
    exact map_zero _
  have h0 : e.symm (0, q) = 0 := by omega
  exact hq (congrArg Prod.snd ((AddEquiv.symm_apply_eq e).1 h0 |>.trans (map_zero e)))

/-- **Definition 5.6** (p. 81): a short exact sequence of modules splits if and only if there is an
isomorphism `φ` from `B` to the direct sum of `A` and `C` such that `φ ∘ i` is the injection of `A`
and `p` is the composite of `φ` with the projection onto `C`. -/
theorem definition_5_6 (S : ShortComplex (ModuleCat.{v} R)) :
    Nonempty S.Splitting ↔ ∃ φ : S.X₂ ≃ₗ[R] S.X₁ × S.X₃,
      (∀ a, φ (S.f a) = (a, 0)) ∧ ∀ b, S.g b = (φ b).2 := by
  constructor
  · rintro ⟨s⟩
    have h1 : ∀ a, s.r (S.f a) = a := fun a => congrArg (fun g => g.hom a) s.f_r
    have h2 : ∀ c, S.g (s.s c) = c := fun c => congrArg (fun g => g.hom c) s.s_g
    have h3 : ∀ b, S.f (s.r b) + s.s (S.g b) = b := fun b => congrArg (fun g => g.hom b) s.id
    have h4 : ∀ a, S.g (S.f a) = 0 := fun a => S.moduleCat_zero_apply a
    have h5 : ∀ c, s.r (s.s c) = 0 := fun c => congrArg (fun g => g.hom c) s.s_r
    refine ⟨LinearEquiv.ofBijective (s.r.hom.prod S.g.hom) ⟨?_, ?_⟩,
      fun a => Prod.ext (h1 a) (h4 a), fun _ => rfl⟩
    · intro b b' hb
      rw [← h3 b, ← h3 b']
      exact congrArg₂ (fun x y => S.f x + s.s y) (congrArg Prod.fst hb) (congrArg Prod.snd hb)
    · rintro ⟨a, c⟩
      refine ⟨S.f a + s.s c, Prod.ext ?_ ?_⟩
      · exact (map_add s.r.hom _ _).trans ((congrArg₂ (· + ·) (h1 a) (h5 c)).trans (add_zero a))
      · exact (map_add S.g.hom _ _).trans ((congrArg₂ (· + ·) (h4 a) (h2 c)).trans (zero_add c))
  · rintro ⟨φ, h₁, h₂⟩
    refine ⟨⟨ModuleCat.ofHom (LinearMap.fst R _ _ ∘ₗ φ.toLinearMap),
      ModuleCat.ofHom (φ.symm.toLinearMap ∘ₗ LinearMap.inr R _ _), ?_, ?_, ?_⟩⟩
    · exact ModuleCat.hom_ext (LinearMap.ext fun a => congrArg Prod.fst (h₁ a))
    · refine ModuleCat.hom_ext (LinearMap.ext fun c => (h₂ _).trans ?_)
      exact congrArg Prod.snd (φ.apply_symm_apply (0, c))
    · refine ModuleCat.hom_ext (LinearMap.ext fun b => φ.injective ?_)
      refine (map_add φ _ _).trans ?_
      refine (congrArg₂ (· + ·) (h₁ _) (φ.apply_symm_apply (0, S.g b))).trans ?_
      refine Prod.ext (add_zero _) ((zero_add _).trans (h₂ b))

/-! ### The long exact sequence -/

/-- **Theorem 5.7** (p. 81), the zig-zag lemma, (5.5): for a short exact sequence
`0 → A → B → C → 0` of chain complexes the sequence
`⋯ → Hₙ(A) → Hₙ(B) → Hₙ(C) → Hₙ₋₁(A) → ⋯` of the homology groups is exact. -/
theorem theorem_5_7 {S : ShortComplex (ChainComplex (ModuleCat.{v} R) ℤ)} (hS : S.ShortExact)
    (n : ℤ) :
    LinearMap.range (homologyMap S.f n).hom = LinearMap.ker (homologyMap S.g n).hom ∧
    LinearMap.range (homologyMap S.g (n + 1)).hom = LinearMap.ker (hS.δ (n + 1) n rfl).hom ∧
    LinearMap.range (hS.δ (n + 1) n rfl).hom = LinearMap.ker (homologyMap S.f n).hom :=
  ⟨(hS.homology_exact₂ n).moduleCat_range_eq_ker,
    (hS.homology_exact₃ (n + 1) n rfl).moduleCat_range_eq_ker,
    (hS.homology_exact₁ (n + 1) n rfl).moduleCat_range_eq_ker⟩

/-- **The value of the connecting homomorphism** in Theorem 5.7: let `b` be an element of `B` in
degree `n + 1` and `a` an element of `A` in degree `n` whose image is the differential of `b`. Then
the image of `b` in `C` is a cycle, `a` is a cycle, and the connecting homomorphism sends the class
of the image of `b` to the class of `a`. -/
theorem theorem_5_7_connecting {S : ShortComplex (ChainComplex (ModuleCat.{v} R) ℤ)}
    (hS : S.ShortExact) (n : ℤ) (b : S.X₂.X (n + 1)) (a : S.X₁.X n)
    (hab : S.f.f n a = S.X₂.d (n + 1) n b) :
    ∃ (h₁ : S.g.f (n + 1) b ∈ LinearMap.ker (S.X₃.d (n + 1) n).hom)
      (h₂ : a ∈ LinearMap.ker (S.X₁.d n (n - 1)).hom),
      hS.δ (n + 1) n rfl (S.X₃.moduleCatKerHomologyClass ((ComplexShape.down ℤ).next_eq' rfl)
        ⟨_, h₁⟩) = S.X₁.moduleCatKerHomologyClass (ChainComplex.next ℤ n) ⟨a, h₂⟩ := by
  have h₁ : S.X₃.d (n + 1) n (S.g.f (n + 1) b) = 0 := by
    rw [Hom.comm_apply, ← hab]
    exact congrArg (fun g => (g.f n).hom a) S.zero
  have h₂ : S.X₁.d n (n - 1) a = 0 := hS.d_eq_zero_of_f_eq_d_apply (n + 1) n b a hab _
  refine ⟨h₁, h₂, ?_⟩
  rw [moduleCatKerHomologyClass_apply, moduleCatKerHomologyClass_apply]
  refine hS.moduleCat_δ_homologyπ (n + 1) n rfl _ b ?_ _ ?_
  · exact (S.X₃.iCycles_moduleCatCyclesMk _ _ _ _ _).symm
  · exact (congrArg (S.f.f n) (S.X₁.iCycles_moduleCatCyclesMk _ _ _ _ _)).trans hab

/-- **The naturality of the long exact sequence** (p. 82): a map of short exact sequences of chain
complexes induces a map of the long exact sequences of the homology groups. -/
theorem section_5_1_naturality {S S' : ShortComplex (ChainComplex (ModuleCat.{v} R) ℤ)}
    (hS : S.ShortExact) (hS' : S'.ShortExact) (φ : S ⟶ S') (n : ℤ) :
    homologyMap S.f n ≫ homologyMap φ.τ₂ n = homologyMap φ.τ₁ n ≫ homologyMap S'.f n ∧
    homologyMap S.g n ≫ homologyMap φ.τ₃ n = homologyMap φ.τ₂ n ≫ homologyMap S'.g n ∧
    hS.δ (n + 1) n rfl ≫ homologyMap φ.τ₁ n =
      homologyMap φ.τ₃ (n + 1) ≫ hS'.δ (n + 1) n rfl := by
  refine ⟨?_, ?_, HomologicalComplex.HomologySequence.δ_naturality φ hS hS' (n + 1) n rfl⟩
  · rw [← homologyMap_comp, ← homologyMap_comp, φ.comm₁₂]
  · rw [← homologyMap_comp, ← homologyMap_comp, φ.comm₂₃]

end CombinatorialAlgebraicTopology
