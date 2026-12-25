module

public import TopComb.WreathPower.CyclicPowers
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

@[expose] public section

/-!
# Cochains of groups

For a group `H` acting on a set `S` let `WreathPower.orbits H S` be the simplicial set whose
simplices of dimension `m` are the orbits of `H` in `Sᵐ⁺¹`.

* `WreathPower.pull_sub_pull_mem_cob`: two equivariant maps induce the same map in cohomology.
* `WreathPower.exists_of_cocycle`: along an equivariant map `S → H`, every cocycle of `orbits H S`
  is the pullback of a cocycle of `orbits H H` up to a coboundary.
* `WreathPower.exists_cochain`: a class of the group cohomology `Hⁿ(G; F)` of Mathlib is given by a
  cocycle of `orbits G G`, and its restrictions along homomorphisms are given by the pullbacks.
-/

noncomputable section

open Finset

namespace TopComb.WreathPower

open ReducedPower SimplicialSet

/-! ### Orbits of tuples -/

section Orbits

variable (H : Type) [Group H] (S : Type) [MulAction H S]

/-- **The orbits of the tuples** in a set with an action of `H`. -/
abbrev orbits : SimplicialSet where
  obj m := Quotient (MulAction.orbitRel H (Fin (m + 1) → S))
  map f := Quotient.map' (fun s => s ∘ f) fun _ _ ⟨h, e⟩ => ⟨h, congrArg (· ∘ f) e⟩
  map_id x := by
    obtain ⟨s, rfl⟩ := Quotient.exists_rep x
    rfl
  map_comp f g x := by
    obtain ⟨s, rfl⟩ := Quotient.exists_rep x
    rfl

instance [Finite S] (m : ℕ) : Finite ((orbits H S).obj m) :=
  inferInstanceAs (Finite (Quotient _))

variable {H S}

/-- The orbit of a tuple. -/
abbrev orbitMk {m : ℕ} (s : Fin (m + 1) → S) : (orbits H S).obj m := Quotient.mk _ s

theorem orbitMk_eq {m : ℕ} {s t : Fin (m + 1) → S} (h : H) (e : ∀ k, h • t k = s k) :
    (orbitMk s : (orbits H S).obj m) = orbitMk t := Quotient.sound ⟨h, funext e⟩

variable {H' : Type} [Group H'] {S' : Type} [MulAction H' S']

/-- **The map of orbits** that is induced by an equivariant map. -/
abbrev orbitsMap (φ : H →* H') (f : S → S') (hf : ∀ (h : H) s, f (h • s) = φ h • f s) :
    SimplicialSet.Hom (orbits H S) (orbits H' S') where
  app m := Quotient.map' (fun s => f ∘ s) fun _ _ ⟨h, e⟩ => ⟨φ h, funext fun k => by
    rw [← e]
    exact (hf h _).symm⟩
  naturality f x := by
    obtain ⟨s, rfl⟩ := Quotient.exists_rep x
    rfl

variable {F : Type} [CommRing F]

theorem orbits_d_apply {m : ℕ} (φ : (orbits H S).obj m → F) (s : Fin (m + 2) → S) :
    (funs F (orbits H S)).d m φ (orbitMk s) =
      ∑ j ∈ range (m + 2), (-1 : F) ^ j * φ (orbitMk (s ∘ face m j)) :=
  funs_d_apply F φ _

/-! ### Homotopy -/

section Homotopy

variable (φ : H →* H') (f g : S → S') (hf : ∀ (h : H) s, f (h • s) = φ h • f s)
  (hg : ∀ (h : H) s, g (h • s) = φ h • g s)

/-- The tuple `(f s₀, …, f sᵢ, g sᵢ, …, g sₘ)`. -/
def prismTuple {m : ℕ} (i : ℕ) (s : Fin (m + 1) → S) : Fin (m + 2) → S' := fun k =>
  if k.1 ≤ i then f (s ⟨min k.1 m, by omega⟩) else g (s ⟨k.1 - 1, by omega⟩)

variable {φ f g} in
include hf hg in
theorem prismTuple_smul {m : ℕ} (i : ℕ) (s : Fin (m + 1) → S) (h : H) (k : Fin (m + 2)) :
    φ h • prismTuple f g i s k = prismTuple f g i (h • s) k := by
  unfold prismTuple
  split_ifs
  · exact (hf h _).symm
  · exact (hg h _).symm

/-- The homotopy between the maps that are induced by `f` and `g`. -/
def prismHomotopy {m : ℕ} (c : (orbits H' S').obj (m + 1) → F) (x : (orbits H S).obj m) : F :=
  Quotient.liftOn x (fun s => ∑ i ∈ range (m + 1), (-1 : F) ^ i * c (orbitMk (prismTuple f g i s)))
    fun s t ⟨h, e⟩ => sum_congr rfl fun i _ => by
      rw [orbitMk_eq (s := prismTuple f g i s) (t := prismTuple f g i t) (φ h) fun k => by
        rw [prismTuple_smul hf hg]
        exact congrArg (prismTuple f g i · k) e]

/-- The tuple `(f s₀, …, f sᵢ₋₁, g sᵢ, …, g sₘ)`. -/
def wallTuple {m : ℕ} (i : ℕ) (s : Fin (m + 1) → S) : Fin (m + 1) → S' := fun k =>
  if k.1 < i then f (s k) else g (s k)

/-- **Homotopy**: two equivariant maps induce the same map in cohomology. -/
theorem pull_sub_pull_mem_cob {m : ℕ} {c : (orbits H' S').obj m → F}
    (hc : (funs F (orbits H' S')).d m c = 0) :
    (funsPull F (orbitsMap φ g hg)).app m c - (funsPull F (orbitsMap φ f hf)).app m c ∈
      (funs F (orbits H S)).cob m := by
  cases m with
  | zero =>
    refine (CosimplicialModule.mem_cob_zero _).2 (funext fun x => ?_)
    obtain ⟨s, rfl⟩ := Quotient.exists_rep x
    have h := (orbits_d_apply c (prismTuple f g 0 s)).symm.trans (congrFun hc _)
    rw [sum_range_succ, sum_range_one, pow_zero, one_mul, pow_one, neg_one_mul,
      ← sub_eq_add_neg] at h
    refine Eq.trans ?_ h
    refine congrArg₂ (fun a b => c a - c b) (congrArg _ (funext fun k => ?_))
      (congrArg _ (funext fun k => ?_))
    · obtain rfl : k = 0 := Fin.ext (by omega)
      rfl
    · obtain rfl : k = 0 := Fin.ext (by omega)
      rfl
  | succ n =>
    refine (CosimplicialModule.mem_cob_succ _).2 ⟨prismHomotopy φ f g hf hg c, funext fun x => ?_⟩
    obtain ⟨s, rfl⟩ := Quotient.exists_rep x
    refine (orbits_d_apply _ s).trans ?_
    have h := prism_sum (R := F) n (fun i j => c (orbitMk (prismTuple f g i (s ∘ face n j))))
      (fun i j => c (orbitMk (prismTuple f g i s ∘ face (n + 1) j)))
      (fun i => c (orbitMk (wallTuple f g i s))) ?_ ?_ ?_ ?_
    · have h₀ : ∑ i ∈ range (n + 2), ∑ j ∈ range (n + 3), (-1 : F) ^ i • (-1 : F) ^ j •
          c (orbitMk (prismTuple f g i s ∘ face (n + 1) j)) = 0 := by
        refine sum_eq_zero fun i _ => ?_
        rw [← smul_sum]
        refine (congrArg ((-1 : F) ^ i • ·) ((orbits_d_apply c (prismTuple f g i s)).symm.trans
          (congrFun hc _))).trans (smul_zero _)
      rw [h₀, zero_add, sum_comm] at h
      have e₁ : (orbitMk (wallTuple f g 0 s) : (orbits H' S').obj (n + 1)) = orbitMk (g ∘ s) :=
        congrArg _ (funext fun k => ite_eq_right (by omega))
      have e₂ : (orbitMk (wallTuple f g (n + 2) s) : (orbits H' S').obj (n + 1)) =
          orbitMk (f ∘ s) := congrArg _ (funext fun k => ite_eq_left k.2)
      rw [e₁, e₂] at h
      refine Eq.trans (sum_congr rfl fun j _ => ?_) h
      change (-1 : F) ^ j * ∑ i ∈ range (n + 1), (-1 : F) ^ i * _ = _
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, smul_eq_mul, mul_left_comm]
    all_goals
      intros
      refine congrArg (fun t => c (orbitMk t)) (funext fun k => ?_)
      have hk := k.2
      simp only [prismTuple, wallTuple, Function.comp_apply, face_val]
      refine ite_congr (propext ?_) (fun _ => congrArg (fun k => f (s k)) (Fin.ext ?_))
        fun _ => congrArg (fun k => g (s k)) (Fin.ext ?_)
      all_goals
        try simp only [face_val]
        split_ifs <;> omega

end Homotopy

/-! ### Equivariant maps to the group -/

/-- **An equivariant map `S → H` induces an isomorphism** from the cohomology of `orbits H H` to
the cohomology of `orbits H S`. -/
theorem exists_of_cocycle [Nonempty S] (l : S → H) (hl : ∀ (h : H) s, l (h • s) = h * l s) {m : ℕ} :
    (∀ c : (orbits H H).obj m → F, (funs F (orbits H H)).d m c = 0 →
      (funsPull F (orbitsMap (.id H) l hl)).app m c ∈ (funs F (orbits H S)).cob m →
        c ∈ (funs F (orbits H H)).cob m) ∧
    ∀ c : (orbits H S).obj m → F, (funs F (orbits H S)).d m c = 0 →
      ∃ b, (funs F (orbits H H)).d m b = 0 ∧
        c - (funsPull F (orbitsMap (.id H) l hl)).app m b ∈ (funs F (orbits H S)).cob m := by
  obtain ⟨s₁⟩ := ‹Nonempty S›
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, l s₀ = 1 := ⟨(l s₁)⁻¹ • s₁, by rw [hl, inv_mul_cancel]⟩
  let j : SimplicialSet.Hom (orbits H H) (orbits H S) :=
    orbitsMap (.id H) (fun h => h • s₀) fun h k => mul_smul h k s₀
  constructor
  · intro c _ h
    have h₁ := (funsPull F j).app_mem_cob h
    refine (congrArg (· ∈ (funs F (orbits H H)).cob m) (funext fun x => ?_)).mp h₁
    obtain ⟨s, rfl⟩ := Quotient.exists_rep x
    refine congrArg (fun t => c (orbitMk t)) (funext fun k => ?_)
    change l (s k • s₀) = s k
    rw [hl, hs₀, mul_one]
  · intro c hc
    refine ⟨(funsPull F j).app m c, ?_, ?_⟩
    · rw [← CosimplicialModule.Hom.app_d, hc, map_zero]
    · have h := pull_sub_pull_mem_cob (.id H) (fun s : S => l s • s₀) id
        (fun h s => by rw [hl, mul_smul]; rfl) (fun _ _ => rfl) hc
      refine (congrArg (· ∈ (funs F (orbits H S)).cob m) (funext fun x => ?_)).mp h
      obtain ⟨s, rfl⟩ := Quotient.exists_rep x
      rfl

end Orbits

/-! ### Comparison with the inhomogeneous cochains -/

section Bar

variable {F : Type} [CommRing F] {G K : Type} [Group G] [Group K]

/-- The tuple `(s₀⁻¹ s₁, …, sₙ₋₁⁻¹ sₙ)`. -/
def bar (n : ℕ) (x : (orbits G G).obj n) : Fin n → G :=
  Quotient.liftOn x (fun s k => (s k.castSucc)⁻¹ * s k.succ) fun s t ⟨h, e⟩ => funext fun k => by
    rw [← e]
    change (h * t k.castSucc)⁻¹ * (h * t k.succ) = _
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem bar_partialProd {n : ℕ} (g : Fin n → G) : bar n (orbitMk (Fin.partialProd g)) = g :=
  funext fun i => Fin.partialProd_right_inv g i

theorem partialProd_bar {n : ℕ} (x : (orbits G G).obj n) :
    orbitMk (Fin.partialProd (bar n x)) = x := by
  obtain ⟨s, rfl⟩ := Quotient.exists_rep x
  exact (orbitMk_eq (s 0) fun k => congrFun (Fin.partialProd_left_inv s) k).symm

omit [CommRing F] in
/-- A cochain of the orbits as an inhomogeneous cochain. -/
theorem exists_eq_comp_bar {n : ℕ} (c : (orbits G G).obj n → F) : ∃ f, c = f ∘ bar n :=
  ⟨fun g => c (orbitMk (Fin.partialProd g)), funext fun x => congrArg c (partialProd_bar x).symm⟩

omit [CommRing F] in
theorem comp_bar_injective {n : ℕ} {f f' : (Fin n → G) → F} (h : f ∘ bar n = f' ∘ bar n) :
    f = f' := funext fun g => by
  rw [← bar_partialProd g]
  exact congrFun h _

/-- **The comparison of the differentials.** -/
theorem d_comp_bar {n : ℕ} (f : (Fin n → G) → F) :
    (funs F (orbits G G)).d n (f ∘ bar n) =
      (inhomogeneousCochains.d (Rep.trivial F G F) n f : (Fin (n + 1) → G) → F) ∘
        bar (n + 1) := by
  funext x
  obtain ⟨s, rfl⟩ := Quotient.exists_rep x
  refine (orbits_d_apply (H := G) (f ∘ bar n) s).trans ?_
  rw [sum_range_succ', add_comm]
  refine congrArg₂ (· + ·) ?_ ((sum_range _).trans (sum_congr rfl fun j _ => ?_))
  · rw [pow_zero, one_mul]
    exact congrArg f (funext fun k => congrArg₂ (fun a b => (s a)⁻¹ * s b) (Fin.ext rfl)
      (Fin.ext rfl))
  · refine congrArg ((-1 : F) ^ (j.1 + 1) * ·) (congrArg f (funext fun k => ?_))
    change (s (face n (j.1 + 1) k.castSucc))⁻¹ * s (face n (j.1 + 1) k.succ) =
      Fin.contractNth j (· * ·) (fun k => (s k.castSucc)⁻¹ * s k.succ) k
    rcases lt_trichotomy k.1 j.1 with h | h | h
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ h]
      refine congrArg₂ (fun a b => (s a)⁻¹ * s b) (Fin.ext ?_) (Fin.ext ?_)
      · exact ite_eq_left (show k.1 < j.1 + 1 by omega)
      · exact ite_eq_left (show k.1 + 1 < j.1 + 1 by omega)
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ h]
      rw [show k.succ.castSucc = k.castSucc.succ from rfl, mul_assoc, mul_inv_cancel_left]
      refine congrArg₂ (fun a b => (s a)⁻¹ * s b) (Fin.ext ?_) (Fin.ext ?_)
      · exact ite_eq_left (show k.1 < j.1 + 1 by omega)
      · exact ite_eq_right (show ¬ k.1 + 1 < j.1 + 1 by omega)
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ h]
      refine congrArg₂ (fun a b => (s a)⁻¹ * s b) (Fin.ext ?_) (Fin.ext ?_)
      · exact ite_eq_right (show ¬ k.1 < j.1 + 1 by omega)
      · exact ite_eq_right (show ¬ k.1 + 1 < j.1 + 1 by omega)

theorem comp_bar_pull {n : ℕ} (φ : K →* G) (f : (Fin n → G) → F) :
    (funsPull F (orbitsMap φ φ (map_mul φ))).app n (f ∘ bar n) = (fun g => f (φ ∘ g)) ∘ bar n := by
  funext x
  obtain ⟨s, rfl⟩ := Quotient.exists_rep x
  refine congrArg f (funext fun k => ?_)
  change (φ _)⁻¹ * φ _ = φ (_⁻¹ * _)
  rw [map_mul, map_inv]

end Bar

/-! ### Classes of the group cohomology -/

section Classes

open CategoryTheory groupCohomology

variable {F : Type} [CommRing F] {G K : Type} [Group G] [Group K]

/-- The restriction `Hⁿ(G; F) → Hⁿ(K; F)` of the group cohomology along a homomorphism. -/
abbrev trivialRes (F : Type) [CommRing F] (φ : K →* G) (n : ℕ) :
    groupCohomology (Rep.trivial F G F) n ⟶ groupCohomology (Rep.trivial F K F) n :=
  groupCohomology.map φ (A := Rep.trivial F G F) (B := Rep.trivial F K F)
    (𝟙 (Rep.trivial F K F)) n

/-- The class of a cocycle is zero if and only if the cocycle is a coboundary. -/
theorem π_eq_zero_iff {n : ℕ} (z : cocycles (Rep.trivial F G F) n) :
    π (Rep.trivial F G F) n z = 0 ↔
      (iCocycles (Rep.trivial F G F) n z : (Fin n → G) → F) ∘ bar n ∈
        (funs F (orbits G G)).cob n := by
  let C := inhomogeneousCochains (Rep.trivial F G F)
  have hinj : Function.Injective (iCocycles (Rep.trivial F G F) n) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have h : ∀ i, (ComplexShape.up ℕ).prev n = i → (π (Rep.trivial F G F) n z = 0 ↔
      ∃ y : C.X i, C.d i n y = iCocycles (Rep.trivial F G F) n z) := by
    intro i hi
    let S := ShortComplex.mk (C.toCycles i n) (C.homologyπ n) (C.toCycles_comp_homologyπ i n)
    have hS : S.Exact := S.exact_of_g_is_cokernel (C.homologyIsCokernel i n hi)
    refine ⟨fun hz => ?_, fun ⟨y, hy⟩ => ?_⟩
    · obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hS z hz
      exact ⟨y, (ConcreteCategory.congr_hom (C.toCycles_i i n) y).symm.trans (congrArg _ hy)⟩
    · have : C.toCycles i n y = z :=
        hinj ((ConcreteCategory.congr_hom (C.toCycles_i i n) y).trans hy)
      rw [← this]
      exact ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ i n) y
  cases n with
  | zero =>
    rw [h 0 CochainComplex.prev_nat_zero, CosimplicialModule.mem_cob_zero]
    rw [C.shape 0 0 (by simp)]
    constructor
    · rintro ⟨y, hy⟩
      rw [← hy]
      rfl
    · intro hz
      exact ⟨0, (comp_bar_injective (f' := 0) hz).symm⟩
  | succ n =>
    rw [h n (CochainComplex.prev_nat_succ n), CosimplicialModule.mem_cob_succ,
      inhomogeneousCochains.d_def]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨(y : (Fin n → G) → F) ∘ bar n, ?_⟩
      rw [d_comp_bar, ← hy]
    · rintro ⟨y, hy⟩
      obtain ⟨f, rfl⟩ := exists_eq_comp_bar y
      rw [d_comp_bar] at hy
      exact ⟨f, comp_bar_injective hy⟩

/-- The restriction of the class of a cocycle is zero if and only if the pullback of the cocycle is
a coboundary. -/
theorem trivialRes_π_eq_zero_iff {n : ℕ} (z : cocycles (Rep.trivial F G F) n) (φ : K →* G) :
    trivialRes F φ n (π (Rep.trivial F G F) n z) = 0 ↔
      (funsPull F (orbitsMap φ φ (map_mul φ))).app n
        ((iCocycles (Rep.trivial F G F) n z : (Fin n → G) → F) ∘ bar n) ∈
          (funs F (orbits K K)).cob n := by
  have h := ConcreteCategory.congr_hom (π_map φ (A := Rep.trivial F G F)
    (B := Rep.trivial F K F) (𝟙 (Rep.trivial F K F)) n) z
  have h' := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    (cochainsMap φ (A := Rep.trivial F G F) (B := Rep.trivial F K F)
      (𝟙 (Rep.trivial F K F))) n) z
  refine (iff_of_eq (congrArg (· = 0) h)).trans ((π_eq_zero_iff _).trans ?_)
  rw [comp_bar_pull]
  exact iff_of_eq (congrArg (fun f : (Fin n → K) → F => f ∘ bar n ∈ _) h')

/-- **A class of the group cohomology is given by a cocycle** of the orbits of the tuples in `G`.
Its restriction along a homomorphism `φ : K → G` is zero if and only if the pullback of the cocycle
to the orbits of the tuples in `K` is a coboundary. -/
theorem exists_cochain {n : ℕ} (x : groupCohomology (Rep.trivial F G F) n) :
    ∃ c : (orbits G G).obj n → F, (funs F (orbits G G)).d n c = 0 ∧
      (x = 0 ↔ c ∈ (funs F (orbits G G)).cob n) ∧
      ∀ {K : Type} [Group K] (φ : K →* G), trivialRes F φ n x = 0 ↔
        (funsPull F (orbitsMap φ φ (map_mul φ))).app n c ∈ (funs F (orbits K K)).cob n := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (π (Rep.trivial F G F) n)).1 inferInstance x
  refine ⟨(iCocycles (Rep.trivial F G F) n z : (Fin n → G) → F) ∘ bar n, ?_, π_eq_zero_iff z,
    fun φ => trivialRes_π_eq_zero_iff z φ⟩
  rw [d_comp_bar]
  have h := ConcreteCategory.congr_hom
    ((inhomogeneousCochains (Rep.trivial F G F)).iCycles_d n (n + 1)) z
  rw [inhomogeneousCochains.d_def] at h
  exact congrArg (· ∘ bar (n + 1)) h

/-- **A cocycle of the orbits of the tuples in `G` gives a class of the group cohomology.** -/
theorem exists_class {n : ℕ} {c : (orbits G G).obj n → F}
    (hc : (funs F (orbits G G)).d n c = 0) :
    ∃ x : groupCohomology (Rep.trivial F G F) n, (x = 0 ↔ c ∈ (funs F (orbits G G)).cob n) ∧
      ∀ {K : Type} [Group K] (φ : K →* G), trivialRes F φ n x = 0 ↔
        (funsPull F (orbitsMap φ φ (map_mul φ))).app n c ∈ (funs F (orbits K K)).cob n := by
  obtain ⟨f, rfl⟩ := exists_eq_comp_bar c
  rw [d_comp_bar] at hc
  have hf : inhomogeneousCochains.d (Rep.trivial F G F) n f = 0 := comp_bar_injective (f' := 0) hc
  have h : (iCocycles (Rep.trivial F G F) n (cocyclesMk f hf) : (Fin n → G) → F) = f :=
    iCocycles_mk (A := Rep.trivial F G F) f hf
  refine ⟨π _ n (cocyclesMk f hf), ?_, fun φ => ?_⟩
  · rw [π_eq_zero_iff, h]
  · rw [trivialRes_π_eq_zero_iff, h]

theorem trivialRes_comp {L : Type} [Group L] (φ : K →* G) (ψ : L →* K) (n : ℕ)
    (x : groupCohomology (Rep.trivial F G F) n) :
    trivialRes F (φ.comp ψ) n x = trivialRes F ψ n (trivialRes F φ n x) :=
  ConcreteCategory.congr_hom (groupCohomology.map_comp (A := Rep.trivial F G F)
    (B := Rep.trivial F K F) (C := Rep.trivial F L F) φ ψ (𝟙 _) (𝟙 _) n) x

end Classes

end TopComb.WreathPower
