module

public import TopComb.InvolutionInvariant.SectionGerms

@[expose] public section

/-!
# Products of three germs

Let `ρ` be a retraction of a neighbourhood `N` of a point `y` of `Y ⊆ X` to `Y` and `κ` a map with
the zero set `Y`. For maps `r` to `N` and `q` to a Euclidean space the products
`(ρ ∘ r)^*α ⌣ (κ ∘ r, q)^*(b × c)` and `r^*(ρ^*α ⌣ κ^*b) ⌣ q^*c` agree up to a factor that is the
same for all points `y` (`TopComb.InvolutionInvariant.exists_germ_assoc`).
-/

noncomputable section

open Set Topology Filter Function TauCeti Module Manifold
open TopComb.FramedManifolds
open TopComb.BaseBordism
open TopComb.InvolutionSignature hiding relCup res pairPull_relCup

namespace TopComb.InvolutionInvariant

variable {G₁ : Type} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁] {p : ℕ}

/-- **Classes at a point in a chart**: the restriction of `α` to the domain of a chart at `y` is the
pull-back of a multiple of a nonzero class of `(ℝᵖ, ℝᵖ ∖ 0)`. -/
theorem exists_toOpen_eq_pointGerm {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace G₁ Y]
    (h₁ : finrank ℝ G₁ = p) {a : PairH ℝ G₁ {0}ᶜ p} (ha : a ≠ 0) {y : Y}
    (α : PairH ℝ Y {y}ᶜ p) : ∃ t : ℝ, toOpen (chartAt G₁ y).source {y}ᶜ p α =
      pointGerm (centredChart_eq_zero 𝓘(ℝ, G₁) y) (t • a) := by
  have hb := bijective_toOpen (k := ℝ) (chartAt G₁ y).open_source isOpen_compl_singleton
    (singleton_compl_subset y) p
  obtain ⟨α₀, hα₀⟩ := hb.2 (pointGerm (centredChart_eq_zero 𝓘(ℝ, G₁) y) a)
  obtain ⟨μ, hμ⟩ : ∃ μ : PairH ℝ Y {y}ᶜ p →ₗ[ℝ] ℝ, ∀ x, x ≠ 0 → μ x ≠ 0 := by
    subst h₁
    let Φ : PairH ℝ Y {y}ᶜ (finrank ℝ G₁) ≃ₗ[ℝ] ℝ :=
      singularCohomologyComplSingletonFinrankEquivSelf (k := ℝ) (ModuleCat.of ℝ ℝ)
        (chartAt G₁ y) (mem_chart_source G₁ y)
    exact ⟨Φ, fun x hx ↦ Φ.map_ne_zero_iff.2 hx⟩
  have h₀ : α₀ ≠ 0 := fun h ↦ by
    refine chartValue_ne_zero (I := 𝓘(ℝ, G₁)) BoundarylessManifold.isInteriorPoint hμ ha ?_
    rw [chartValue, ← hα₀, h, map_zero, map_zero]
  obtain ⟨t, rfl⟩ := exists_eq_smul_of_ne_zero G₁ h₁ h₀ α
  exact ⟨t, by rw [map_smul, hα₀, pointGerm, pointGerm, map_smul]⟩

variable {X R F V : Type} [TopologicalSpace X] [T1Space X] [NormedAddCommGroup R] [NormedSpace ℝ R]
  [FiniteDimensional ℝ R] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace V] [T1Space V] {Y : Set X} [T2Space Y] [ChartedSpace G₁ Y] {q s u v n : ℕ}

variable (X V Y) in
/-- **The factor of three-fold products of germs**: `(ρ ∘ r)^*α ⌣ (κ ∘ r, w)^*(b × c)` has `ε` times
the value of `r^*β ⌣ w^*c`, where `β` is the class of `(X, X ∖ y)` that is `ρ^*α ⌣ κ^*b` near `y`,
for all points `y` of `Y`, all retractions `ρ` to `Y`, all maps `κ` with the zero set `Y`, and all
maps `r`, `w`. -/
def IsGermFactor (hu : q + s = u) (hv : p + q = v) (hn : p + u = n) (hn' : v + s = n)
    (b : PairH ℝ R {0}ᶜ q) (c : PairH ℝ F {0}ᶜ s) (ε : ℝ) : Prop :=
  ∀ (y : Y) {N : Set X} {ρ : C(N, Y)} {κ : C(N, R)}
    (hρ : ∀ (x : N) (h : x.1 ∈ Y), ρ x = ⟨x, h⟩) (hκ : ∀ x, κ x = 0 → x.1 ∈ Y)
    {O : Set V} (hO : IsOpen O) {v₀ : V} (hv₀ : ({v₀}ᶜ : Set V)ᶜ ⊆ O) (r : C(O, N))
    (_ : ∀ z : O, z.1 = v₀ → (r z).1 = y.1) (w : C(O, F))
    (hZ : ∀ z ∈ trace O {v₀}ᶜ, (ρ.comp r) z ∈ ({y}ᶜ : Set Y) ∨
      ((κ.comp r).prodMk w) z ∈ ({0}ᶜ : Set (R × F)))
    (hZ' : ∀ z ∈ trace O {v₀}ᶜ, ((inclMap N).comp r) z ∈ ({y.1}ᶜ : Set X) ∨
      w z ∈ ({0}ᶜ : Set F))
    (α : PairH ℝ Y {y}ᶜ p) (β : PairH ℝ X {y.1}ᶜ v)
    (_ : toOpen N {y.1}ᶜ v β = germClass hρ hκ hv α b) (μ : PairH ℝ V {v₀}ᶜ n →ₗ[ℝ] ℝ),
    localValue μ subset_rfl isOpen_compl_singleton hO hv₀
        (relCup (ρ.comp r) ((κ.comp r).prodMk w) isOpen_compl_singleton isOpen_compl_singleton
          hZ hn α (timesClass hu b c)) =
      ε * localValue μ subset_rfl isOpen_compl_singleton hO hv₀
        (relCup ((inclMap N).comp r) w isOpen_compl_singleton isOpen_compl_singleton hZ' hn' β c)

/-- **The product of three germs**: there is a factor `ε ≠ 0`, which depends only on the classes of
the Euclidean spaces. -/
theorem exists_germ_assoc (h₁ : finrank ℝ G₁ = p) (h₂ : finrank ℝ R = q) (h₃ : finrank ℝ F = s)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 2 ≤ s) (hu : q + s = u) (hv : p + q = v) (hn : p + u = n)
    (hn' : v + s = n) {b : PairH ℝ R {0}ᶜ q} (hb : b ≠ 0) {c : PairH ℝ F {0}ᶜ s} (hc : c ≠ 0) :
    ∃ ε : ℝ, ε ≠ 0 ∧ IsGermFactor X V Y hu hv hn hn' b c ε := by
  obtain ⟨a, ha, -, -⟩ := exists_generator G₁
  subst h₁
  obtain ⟨ε, hε₀, hε⟩ := exists_relCup_assoc rfl h₂ h₃ hp hq hs hu hv hn hn' ha hb hc
  refine ⟨ε, hε₀, fun y N ρ κ hρ hκ O hO v₀ hv₀ r hr w hZ hZ' α β hβ μ ↦ ?_⟩
  obtain ⟨t, ht⟩ := exists_toOpen_eq_pointGerm rfl ha α
  let S : Set Y := (chartAt G₁ y).source
  have hS : IsOpen S := (chartAt G₁ y).open_source
  let φ := centredChart 𝓘(ℝ, G₁) y
  have hS' : IsOpen (trace S {y}ᶜ) := isOpen_compl_singleton.preimage continuous_subtype_val
  -- the neighbourhoods on which the retraction is in the chart
  let N₂ : Set X := Subtype.val '' (ρ ⁻¹' S)
  have hN₂ : N₂ ⊆ N := by
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  have hN₂S (z : N₂) : ρ (inclOf hN₂ z) ∈ S := by
    obtain ⟨x, hx, hxz⟩ := z.2
    rwa [show x = inclOf hN₂ z from Subtype.ext hxz] at hx
  let O₂ : Set V := Subtype.val '' ((ρ.comp r) ⁻¹' S)
  have hO₂ : IsOpen O₂ := hO.isOpenMap_subtype_val _ (hS.preimage (ρ.comp r).continuous)
  have hOO : O₂ ⊆ O := by
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  have hO₂S (z : O₂) : ρ (r (inclOf hOO z)) ∈ S := by
    obtain ⟨x, hx, hxz⟩ := z.2
    rwa [show x = inclOf hOO z from Subtype.ext hxz] at hx
  have hv₂ : ({v₀}ᶜ : Set V)ᶜ ⊆ O₂ := by
    rw [compl_compl, singleton_subset_iff] at hv₀ ⊢
    refine ⟨⟨v₀, hv₀⟩, ?_, rfl⟩
    have h₄ : ρ (r ⟨v₀, hv₀⟩) = y := (hρ _ (by rw [hr _ rfl]; exact y.2)).trans
      (Subtype.ext (hr _ rfl))
    change ρ (r ⟨v₀, hv₀⟩) ∈ S
    exact h₄ ▸ mem_chart_source G₁ y
  let r₂ : C(O₂, N₂) := ⟨fun z ↦ ⟨r (inclOf hOO z), _, hO₂S z, rfl⟩, by fun_prop⟩
  let ρ₂ : C(N₂, S) := ⟨fun z ↦ ⟨ρ (inclOf hN₂ z), hN₂S z⟩, by fun_prop⟩
  let κ₂ : C(N₂, R) := κ.comp (inclOf hN₂)
  let w₂ : C(O₂, F) := w.comp (inclOf hOO)
  rw [← localValue_shrink μ subset_rfl isOpen_compl_singleton hO₂ hv₂ hO hOO,
    ← localValue_shrink μ subset_rfl isOpen_compl_singleton hO₂ hv₂ hO hOO]
  have h₅ : ∀ z ∈ trace N₂ {y.1}ᶜ, ρ₂ z ∈ trace S {y}ᶜ ∨ κ₂ z ∈ ({0}ᶜ : Set R) := fun z hz ↦
    mem_or_of_retraction hρ hκ (inclOf hN₂ z) hz
  -- the germ in `X`
  have hf : MapsTo ((φ.comp ρ₂).prodMk κ₂) (trace N₂ {y.1}ᶜ) {0}ᶜ := fun z hz h ↦ by
    rcases h₅ z hz with h₆ | h₆
    · exact h₆ (centredChart_eq_zero 𝓘(ℝ, G₁) y _ (congrArg Prod.fst h))
    · exact h₆ (congrArg Prod.snd h)
  have h₇ : InvolutionSignature.shrink hN₂ {y.1}ᶜ v (germClass hρ hκ hv α b) =
      pairPull ((φ.comp ρ₂).prodMk κ₂) hf v (timesClass hv (t • a) b) := by
    refine (pairPull_relCup _ _ _ hv α (inclOf hN₂) _ b).trans ?_
    refine (relCup_pairPull_left hS' isOpen_compl_singleton isOpen_compl_singleton (inclMap S)
      (mapsTo_inclMap S {y}ᶜ) h₅ hv α b).symm.trans ?_
    refine (congrArg (fun x ↦ relCup ρ₂ κ₂ hS' isOpen_compl_singleton h₅ hv x b) ht).trans ?_
    refine (relCup_pairPull_left hS' isOpen_compl_singleton isOpen_compl_singleton φ
      (mapsTo_of_forall (centredChart_eq_zero 𝓘(ℝ, G₁) y)) h₅ hv (t • a) b).trans ?_
    exact (pairPull_relCup (f₁ := (ContinuousMap.fst : C(G₁ × R, G₁))) (f₂ := ContinuousMap.snd)
      isOpen_compl_singleton isOpen_compl_singleton (forall_mem_compl_zero 0) hv (t • a) _ hf
        b).symm
  -- the two products on the smaller neighbourhood
  have h₈ : ∀ z ∈ trace O₂ {v₀}ᶜ, ρ₂ (r₂ z) ∈ trace S {y}ᶜ ∨
      ((κ₂.comp r₂).prodMk w₂) z ∈ ({0}ᶜ : Set (R × F)) := fun z hz ↦ hZ (inclOf hOO z) hz
  have h₉ : ∀ z ∈ trace O₂ {v₀}ᶜ, r₂ z ∈ trace N₂ {y.1}ᶜ ∨ w₂ z ∈ ({0}ᶜ : Set F) :=
    fun z hz ↦ hZ' (inclOf hOO z) hz
  have hN' : IsOpen (trace N₂ {y.1}ᶜ) := isOpen_compl_singleton.preimage continuous_subtype_val
  have e₁ : InvolutionSignature.shrink hOO {v₀}ᶜ n (relCup (ρ.comp r) ((κ.comp r).prodMk w)
      isOpen_compl_singleton isOpen_compl_singleton hZ hn α (timesClass hu b c)) =
        relCup ((φ.comp ρ₂).comp r₂) ((κ₂.comp r₂).prodMk w₂) isOpen_compl_singleton
          isOpen_compl_singleton (fun z hz ↦ (h₈ z hz).imp_left fun h ↦
            mapsTo_of_forall (centredChart_eq_zero 𝓘(ℝ, G₁) y) h) hn (t • a)
            (timesClass hu b c) := by
    refine (pairPull_relCup _ _ _ hn α (inclOf hOO) _ _).trans ?_
    refine (relCup_pairPull_left (f₁ := ρ₂.comp r₂) hS' isOpen_compl_singleton
      isOpen_compl_singleton (inclMap S) (mapsTo_inclMap S {y}ᶜ) h₈ hn α _).symm.trans ?_
    refine (congrArg (fun x ↦ relCup (ρ₂.comp r₂) _ hS' isOpen_compl_singleton h₈ hn x
      (timesClass hu b c)) ht).trans ?_
    exact relCup_pairPull_left hS' isOpen_compl_singleton isOpen_compl_singleton φ
      (mapsTo_of_forall (centredChart_eq_zero 𝓘(ℝ, G₁) y)) h₈ hn (t • a) _
  have e₂ : InvolutionSignature.shrink hOO {v₀}ᶜ n (relCup ((inclMap N).comp r) w
      isOpen_compl_singleton isOpen_compl_singleton hZ' hn' β c) =
        relCup (((φ.comp ρ₂).comp r₂).prodMk (κ₂.comp r₂)) w₂ isOpen_compl_singleton
          isOpen_compl_singleton (fun z hz ↦ (h₉ z hz).imp_left fun h ↦ hf h) hn'
            (timesClass hv (t • a) b) c := by
    refine (pairPull_relCup _ _ _ hn' β (inclOf hOO) _ _).trans ?_
    refine (relCup_pairPull_left (f₁ := r₂) hN' isOpen_compl_singleton isOpen_compl_singleton
      (inclMap N₂) (mapsTo_inclMap N₂ {y.1}ᶜ) h₉ hn' β _).symm.trans ?_
    have h₆ : toOpen N₂ {y.1}ᶜ v β = _ := (shrink_toOpen hN₂ _ v β).symm.trans
      ((congrArg _ hβ).trans h₇)
    refine (congrArg (fun x ↦ relCup r₂ w₂ hN' isOpen_compl_singleton h₉ hn' x c) h₆).trans ?_
    exact relCup_pairPull_left hN' isOpen_compl_singleton isOpen_compl_singleton _ hf h₉ hn' _ c
  have e₃ : timesClass hv (t • a) b = t • timesClass hv a b := by
    rw [timesClass, map_smul, LinearMap.smul_apply]
  rw [e₁, e₂, e₃, map_smul, LinearMap.smul_apply, hε _ _ _ _ (fun z hz ↦ (h₉ z hz).imp_left
    fun h ↦ hf h), map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, mul_left_comm]

end TopComb.InvolutionInvariant
