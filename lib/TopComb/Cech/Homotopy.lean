module

public import TopComb.Cech.ContiguityChain
public import TopComb.Cech.Spheres
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Topology.Homotopy.Equiv

@[expose] public section

/-!
# Homotopy invariance of Čech cohomology

For a paracompact Hausdorff space `X`, homotopic maps `f₀ ≃ f₁ : X → Y` induce the same map
`Ȟⁿ(Y, B; M) → Ȟⁿ(X, A; M)` in Čech cohomology, for a homotopy carrying `[0, 1] × A` into `B`
(`Cech.cohomologyMap_eq_of_homotopy`), in every degree, for every coefficient module and for both
nerve subcomplexes `K(𝒰|A)` and `K̄(𝒰|A)`. The space `Y` is arbitrary. For compact spaces this
is Eilenberg–Steenrod, Chapter IX; Bredon, *Introduction to Compact Transformation Groups*, uses
it for paracompact spaces, e.g. in the proof of Corollary III.7.14 (pp. 146–147), where the
mapping cylinder is replaced by its deformation retract.

**Proof.** It suffices that the two inclusions `j₀, j₁ : X → [0, 1] × X`, `j_t x = (t, x)`, induce
the same map. Let `𝒲` be an open covering of `[0, 1] × X`.

* Every point `y` has an open neighbourhood `O_y` and a width `δ_y > 0` such that every slab
  `[a, a + δ_y] × O_y` lies in a member of `𝒲` (`Cech.exists_hasSlabs`: the tube lemma and a
  Lebesgue number of `[0, 1]`).
* A partition of unity gives a continuous `μ : X → (0, ∞)` with `3 μ(x) ≤ δ_y` for some `y` with
  `x ∈ O_y` (`Cech.exists_scale`). The functions `τ_k(x) = min(1, k μ(x))` start at `0`, move by
  at most `μ(x)` at each step, and reach `1` near every point after finitely many steps.
* Small neighbourhoods `V_x` on which `τ_0, …, τ_{K(x)}` vary by less than `μ(x)` form an open
  covering `𝒱` of `X`, with vertex maps `p_k : K(𝒱) → K(𝒲)` such that `p_k(V)` contains the
  graphs of `τ_k` and `τ_{k+1}` over `V`; `p_k` is eventually constant at every vertex
  (`Cech.exists_seq_projections`).
* So `p_k` and `p_{k+1}` are projections along the same map `x ↦ (τ_{k+1}(x), x)` and are
  contiguous; `p_0` is a projection along `j₀` and the limit along `j₁`. The number of steps is
  unbounded when `X` is not compact, and the sum of the prism operators of all steps
  (`Smith.cohomologyMap_eq_of_seqContiguous`) shows that `p_0` and the limit induce the same map
  on the cohomology of the nerves (`Cech.cohomologyMap_prodMk_zero_eq_one`).

Corollaries: homotopy equivalences of pairs of paracompact Hausdorff spaces induce isomorphisms
(`Cech.cohomologyIsoOfHomotopyEquivPair`, `Cech.cohomologyIsoOfHomotopyEquiv`), and so does the
inclusion of a deformation retract (`Cech.isIso_cohomologyMap_of_deformationRetract`).
-/

noncomputable section

open Set CategoryTheory Topology Filter
open scoped unitInterval

namespace TopComb.Cech

universe u v

open GCovering

section Slabs

variable {X : Type u} [TopologicalSpace X]

/-- **Slabs of width `δ` over `O`**: every slab `[a, a + δ] × O` of `[0, 1] × X` lies in a member
of the covering `𝒲`. -/
def HasSlabs (𝒲 : Covering (I × X)) (O : Set X) (δ : ℝ) : Prop :=
  ∀ a : ℝ, ∃ W ∈ 𝒲.sets, ∀ t : I, a ≤ (t : ℝ) → (t : ℝ) ≤ a + δ → ∀ z ∈ O, (t, z) ∈ W

/-- **Local slabs** (the tube lemma with a Lebesgue number of `[0, 1]`): every point of `X` has
an open neighbourhood `O` and a width `δ > 0` such that the slabs of width `δ` over `O` lie in
members of `𝒲`. -/
theorem exists_hasSlabs (𝒲 : Covering (I × X)) (y : X) :
    ∃ O : Set X, IsOpen O ∧ y ∈ O ∧ ∃ δ : ℝ, 0 < δ ∧ HasSlabs 𝒲 O δ := by
  have hW : ∀ t : I, ∃ W ∈ 𝒲.sets, ∃ r : ℝ, 0 < r ∧ ∃ v ∈ 𝓝 y,
      Metric.ball t r ×ˢ v ⊆ W := by
    intro t
    obtain ⟨W, hW, htW⟩ := 𝒲.exists_mem (t, y)
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp ((𝒲.isOpen W hW).mem_nhds htW)
    obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.mp hu
    exact ⟨W, hW, r, hr, v, hv, (Set.prod_mono hru le_rfl).trans huv⟩
  choose W hW r hr v hv hWv using hW
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun t : I => Metric.ball t (r t))
    (fun _ => Metric.isOpen_ball) fun t _ => mem_iUnion.mpr ⟨t, Metric.mem_ball_self (hr t)⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := univ)
    (c := fun t : T => Metric.ball (t : I) (r t)) isCompact_univ (fun _ => Metric.isOpen_ball)
    fun s hs => by
      obtain ⟨t, ht, hst⟩ := mem_iUnion₂.mp (hT hs)
      exact mem_iUnion.mpr ⟨⟨t, ht⟩, hst⟩
  refine ⟨⋂ t ∈ T, interior (v t), isOpen_biInter_finset fun t _ => isOpen_interior,
    mem_iInter₂.mpr fun t _ => mem_interior_iff_mem_nhds.mpr (hv t), δ / 2, half_pos hδ,
    fun a => ?_⟩
  by_cases hne : ∃ s : I, a ≤ (s : ℝ) ∧ (s : ℝ) ≤ a + δ / 2
  · obtain ⟨s, hs₁, hs₂⟩ := hne
    obtain ⟨⟨t, htT⟩, hball⟩ := hleb s (mem_univ s)
    refine ⟨W t, hW t, fun t' h₁ h₂ z hz => hWv t ⟨hball ?_,
      interior_subset (mem_iInter₂.mp hz t htT)⟩⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · obtain ⟨W₀, hW₀, -⟩ := 𝒲.exists_mem ((0 : I), y)
    exact ⟨W₀, hW₀, fun t h₁ h₂ => absurd ⟨t, h₁, h₂⟩ hne⟩

/-- **A continuous scale below the slab widths** (by a partition of unity): for open sets
`O y ∋ y` with widths `δ y > 0` on a paracompact Hausdorff space, there is a continuous
`μ : X → ℝ` with `μ x > 0` and `3 μ(x) ≤ δ y` for some `y` with `x ∈ O y`. -/
theorem exists_scale [T2Space X] [ParacompactSpace X] (O : X → Set X) (hO : ∀ y, IsOpen (O y))
    (hyO : ∀ y, y ∈ O y) (δ : X → ℝ) (hδ : ∀ y, 0 < δ y) :
    ∃ μ : C(X, ℝ), ∀ x, 0 < μ x ∧ ∃ y, x ∈ O y ∧ 3 * μ x ≤ δ y := by
  have hconv : ∀ x, Convex ℝ {c : ℝ | 0 < c ∧ ∃ y, x ∈ O y ∧ 3 * c ≤ δ y} := fun x =>
    Set.OrdConnected.convex ⟨fun c₁ h₁ c₂ h₂ c hc => by
      obtain ⟨y, hy, hy'⟩ := h₂.2
      exact ⟨h₁.1.trans_le hc.1, y, hy, by linarith [hc.2]⟩⟩
  refine exists_continuous_forall_mem_convex_of_local_const hconv fun x =>
    ⟨δ x / 3, ?_⟩
  filter_upwards [(hO x).mem_nhds (hyO x)] with z hz
  exact ⟨by linarith [hδ x], x, hz, by linarith⟩

end Slabs

section Steps

variable {X : Type u}

/-- **The time functions** `τ_k(x) = min(1, k μ(x))`, as points of `[0, 1]`. -/
def stepTime (μ : X → ℝ) (k : ℕ) (x : X) : I :=
  Set.projIcc 0 1 zero_le_one (k * μ x)

variable {μ : X → ℝ} {x : X}

/-- `τ_0 = 0`. -/
theorem stepTime_zero (x : X) : stepTime μ 0 x = 0 := by
  rw [stepTime, Nat.cast_zero, zero_mul, Set.projIcc_left]
  rfl

/-- `τ_k(x) = 1` once `k μ(x) ≥ 1`. -/
theorem stepTime_eq_one {k : ℕ} {x : X} (h : 1 ≤ k * μ x) : stepTime μ k x = 1 := by
  rw [stepTime, Set.projIcc_of_right_le _ h]
  rfl

/-- `|τ_k(z) − τ_k(x)| ≤ k |μ(z) − μ(x)|`. -/
theorem abs_stepTime_sub_le (k : ℕ) (x z : X) :
    |(stepTime μ k z : ℝ) - stepTime μ k x| ≤ k * |μ z - μ x| := by
  refine (Set.abs_projIcc_sub_projIcc zero_le_one).trans_eq ?_
  rw [← mul_sub, abs_mul, Nat.abs_cast]

/-- `τ_k ≤ τ_{k+1}` for `μ ≥ 0`. -/
theorem stepTime_le_succ (hμ : 0 ≤ μ x) (k : ℕ) :
    (stepTime μ k x : ℝ) ≤ stepTime μ (k + 1) x :=
  Subtype.coe_le_coe.mpr (Set.monotone_projIcc zero_le_one
    (mul_le_mul_of_nonneg_right (by simp) hμ))

/-- `τ_{k+1} ≤ τ_k + μ` for `μ ≥ 0`: each step moves by at most `μ`. -/
theorem stepTime_succ_le (hμ : 0 ≤ μ x) (k : ℕ) :
    (stepTime μ (k + 1) x : ℝ) ≤ stepTime μ k x + μ x := by
  have h := (abs_le.mp (Set.abs_projIcc_sub_projIcc (zero_le_one' ℝ) (c := (k + 1 : ℕ) * μ x)
    (d := k * μ x))).2
  have e : ((k + 1 : ℕ) : ℝ) * μ x - k * μ x = μ x := by push_cast; ring
  rw [e, abs_of_nonneg hμ] at h
  exact sub_le_iff_le_add'.mp h

end Steps

section Projections

variable {X : Type u} [TopologicalSpace X]

/-- **Nerve maps along a subdivision of `[0, 1]`** (the key construction): for an open covering
`𝒲` of `[0, 1] × X`, `X` paracompact Hausdorff, there are an open covering `𝒱` of `X`, functions
`τ_k : X → [0, 1]` with `τ_0 = 0`, and vertex maps `p_k : K(𝒱) → K(𝒲)` such that `p_k` is a
projection along `x ↦ (τ_k(x), x)` and along `x ↦ (τ_{k+1}(x), x)`, `p_k(V) = p_{N(V)}(V)` for
`k ≥ N(V)`, and the limit `V ↦ p_{N(V)}(V)` is a projection along `x ↦ (1, x)`. -/
theorem exists_seq_projections [T2Space X] [ParacompactSpace X] (𝒲 : Covering (I × X)) :
    ∃ (𝒱 : Covering X) (τ : ℕ → X → I) (p : ℕ → 𝒱.Vertex → 𝒲.Vertex) (N : 𝒱.Vertex → ℕ),
      (∀ x, τ 0 x = 0) ∧
      (∀ k, IsProjectionAlong (fun x => (τ k x, x)) 𝒱 𝒲 (p k)) ∧
      (∀ k, IsProjectionAlong (fun x => (τ (k + 1) x, x)) 𝒱 𝒲 (p k)) ∧
      (∀ V k, N V ≤ k → p k V = p (N V) V) ∧
      IsProjectionAlong (fun x => ((1 : I), x)) 𝒱 𝒲 (fun V => p (N V) V) := by
  choose O hO hyO δ hδ hslab using exists_hasSlabs 𝒲
  obtain ⟨μ, hμ⟩ := exists_scale O hO hyO δ hδ
  choose hμpos y hxy h3 using hμ
  -- the number of steps after which `τ_k = 1` near `x`, and the neighbourhoods `V x`
  set K : X → ℕ := fun x => ⌈2 / μ x⌉₊ with hK
  set V : X → Set X := fun x => O (y x) ∩ {z | |μ z - μ x| < μ x / (K x + 1)} with hV
  have hVopen : ∀ x, IsOpen (V x) := fun x =>
    (hO _).inter (isOpen_lt (by fun_prop) continuous_const)
  have hxV : ∀ x, x ∈ V x := fun x =>
    ⟨hxy x, show |μ x - μ x| < _ by
      rw [sub_self, abs_zero]; exact div_pos (hμpos x) (by positivity)⟩
  have hVz : ∀ x, ∀ z ∈ V x, |μ z - μ x| < μ x / (K x + 1) := fun x z hz => hz.2
  have hK1 : ∀ x, 2 / μ x ≤ K x := fun x => Nat.le_ceil _
  have hhalf : ∀ x, ∀ z ∈ V x, μ x / 2 ≤ μ z := by
    intro x z hz
    have h1 : μ x / (K x + 1) ≤ μ x / 2 := by
      have : (1 : ℝ) ≤ K x := by
        have := hK1 x
        have h2 : (0 : ℝ) < 2 / μ x := div_pos two_pos (hμpos x)
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h => by simp [h] at this; linarith
      exact div_le_div_of_nonneg_left (hμpos x).le two_pos (by linarith)
    have := (abs_lt.mp (hVz x z hz)).1
    linarith
  have hone : ∀ x, ∀ z ∈ V x, ∀ k, K x ≤ k → stepTime μ k z = 1 := by
    intro x z hz k hk
    refine stepTime_eq_one ?_
    have hk' : (2 / μ x) ≤ k := (hK1 x).trans (by exact_mod_cast hk)
    have e : 2 / μ x * (μ x / 2) = 1 := by field_simp [(hμpos x).ne']
    calc (1 : ℝ) = 2 / μ x * (μ x / 2) := e.symm
      _ ≤ k * μ z := mul_le_mul hk' (hhalf x z hz) (by linarith [hμpos x]) (by positivity)
  have hclose : ∀ x, ∀ z ∈ V x, ∀ k, |(stepTime μ k z : ℝ) - stepTime μ k x| ≤ μ x := by
    intro x z hz k
    by_cases hk : K x ≤ k
    · rw [hone x z hz k hk, hone x x (hxV x) k hk, sub_self, abs_zero]
      exact (hμpos x).le
    · refine (abs_stepTime_sub_le k x z).trans ?_
      have hk' : (k : ℝ) ≤ K x := by exact_mod_cast (not_le.mp hk).le
      calc (k : ℝ) * |μ z - μ x| ≤ K x * (μ x / (K x + 1)) :=
            mul_le_mul hk' (hVz x z hz).le (abs_nonneg _) (by positivity)
        _ ≤ μ x := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [hμpos x]
  have hW : ∀ x k, ∃ W ∈ 𝒲.sets, ∀ z ∈ V x,
      (stepTime μ k z, z) ∈ W ∧ (stepTime μ (k + 1) z, z) ∈ W := by
    intro x k
    obtain ⟨W, hW, hWs⟩ := hslab (y x) (stepTime μ k x - μ x)
    refine ⟨W, hW, fun z hz => ⟨hWs _ ?_ ?_ z hz.1, hWs _ ?_ ?_ z hz.1⟩⟩
    · linarith [(abs_le.mp (hclose x z hz k)).1]
    · linarith [(abs_le.mp (hclose x z hz k)).2, h3 x, hμpos x]
    · linarith [(abs_le.mp (hclose x z hz (k + 1))).1,
        stepTime_le_succ (μ := μ) (x := x) (hμpos x).le k]
    · linarith [(abs_le.mp (hclose x z hz (k + 1))).2, h3 x,
        stepTime_succ_le (μ := μ) (x := x) (hμpos x).le k]
  choose Wf hWf hWfz using hW
  let 𝒱 : Covering X := ofSets (range V) (by rintro _ ⟨x, rfl⟩; exact hVopen x)
    (eq_univ_of_forall fun x => mem_sUnion.mpr ⟨V x, ⟨x, rfl⟩, hxV x⟩)
  have hpt : ∀ W : 𝒱.Vertex, ∃ x, V x = W.val := fun W => W.mem
  choose pt hpt using hpt
  have hmem : ∀ (W : 𝒱.Vertex) z, z ∈ W.val → z ∈ V (pt W) := fun W z hz => (hpt W).symm ▸ hz
  -- the vertex maps before stabilization
  let p' : ℕ → 𝒱.Vertex → 𝒲.Vertex := fun k W =>
    ⟨Wf (pt W) k, hWf _ _, ⟨_, (hWfz (pt W) k _ (hmem W _ W.nonempty.some_mem)).1⟩⟩
  have hp' : ∀ k (W : 𝒱.Vertex) z, z ∈ W.val →
      (stepTime μ k z, z) ∈ (p' k W).val ∧ (stepTime μ (k + 1) z, z) ∈ (p' k W).val :=
    fun k W z hz => hWfz (pt W) k z (hmem W z hz)
  refine ⟨𝒱, stepTime μ, fun k W => p' (min k (K (pt W))) W, fun W => K (pt W),
    stepTime_zero, fun k W z hz => ?_, fun k W z hz => ?_, fun W k hk => ?_, fun W z hz => ?_⟩
  · change (stepTime μ k z, z) ∈ (p' (min k (K (pt W))) W).val
    rcases le_total k (K (pt W)) with hk | hk
    · rw [min_eq_left hk]; exact (hp' k W z hz).1
    · rw [min_eq_right hk]
      have h := (hp' (K (pt W)) W z hz).1
      rwa [hone _ z (hmem W z hz) _ le_rfl, ← hone _ z (hmem W z hz) k hk] at h
  · change (stepTime μ (k + 1) z, z) ∈ (p' (min k (K (pt W))) W).val
    rcases lt_or_ge k (K (pt W)) with hk | hk
    · rw [min_eq_left hk.le]; exact (hp' k W z hz).2
    · rw [min_eq_right hk]
      have h := (hp' (K (pt W)) W z hz).1
      rwa [hone _ z (hmem W z hz) _ le_rfl, ← hone _ z (hmem W z hz) (k + 1)
        (hk.trans (Nat.le_succ k))] at h
  · simp only [min_eq_right hk, min_self]
  · change ((1 : I), z) ∈ (p' (min (K (pt W)) (K (pt W))) W).val
    rw [min_self]
    have h := (hp' (K (pt W)) W z hz).1
    rwa [hone _ z (hmem W z hz) _ le_rfl] at h

end Projections

section Invariance

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {R : Type v} [CommRing R]
  (k : NerveKind) (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The ends of the cylinder induce the same map**: for the inclusions
`j₀, j₁ : X → [0, 1] × X`, `j_t x = (t, x)`, with `X` paracompact Hausdorff and `B ⊆ [0, 1] × X`
containing `[0, 1] × A`, `j₀^* = j₁^* : Ȟⁿ([0, 1] × X, B; M) → Ȟⁿ(X, A; M)`. -/
theorem cohomologyMap_prodMk_zero_eq_one [T2Space X] [ParacompactSpace X] {A : Set X}
    {B : Set (I × X)} (hAB : ∀ t : I, ∀ x ∈ A, (t, x) ∈ B)
    (h₀ : A ⊆ (fun x => ((0 : I), x)) ⁻¹' B) (h₁ : A ⊆ (fun x => ((1 : I), x)) ⁻¹' B) :
    cohomologyMap (G := PUnit.{1}) k M n (continuous_const.prodMk continuous_id)
      (fun _ _ => rfl) h₀ =
      cohomologyMap k M n (continuous_const.prodMk continuous_id) (fun _ _ => rfl) h₁ := by
  refine cohomology_hom_ext fun 𝒲 => ?_
  obtain ⟨𝒱, τ, p, N, hτ0, hp, hp', hN, hp1⟩ := exists_seq_projections 𝒲
  have hp0 : IsProjectionAlong (fun x => ((0 : I), x)) 𝒱 𝒲 (p 0) := fun V z hz => by
    have h := hp 0 V hz
    rwa [mem_preimage, hτ0] at h
  rw [toCohomology_comp_cohomologyMap _ _ hp0 h₀, toCohomology_comp_cohomologyMap _ _ hp1 h₁]
  congr 1
  have hAτ : ∀ j, A ⊆ (fun x => (τ j x, x)) ⁻¹' B := fun j x hx => hAB _ x hx
  exact (Smith.cohomologyMap_eq_of_seqContiguous (F := fun j => (hp j).simplicialMap) (N := N)
    hp1.simplicialMap (fun V j hj => hN V j hj)
    (fun j => (hp' j).areContiguous (hp (j + 1)))
    (fun j _ hs => (hp' j).union_image_mem_subnerve (hp (j + 1)) (hAτ (j + 1)) hs)
    (fun _ hs => hp1.image_mem_subnerve h₁ hs) M n).symm

/-- **Homotopy invariance of Čech cohomology**: for a paracompact Hausdorff space `X`, any space
`Y` and a homotopy `F : f₀ ≃ f₁` of maps `X → Y` carrying `[0, 1] × A` into `B`, the maps
`f₀^*, f₁^* : Ȟⁿ(Y, B; M) → Ȟⁿ(X, A; M)` agree, for every coefficient module `M`, every degree
`n` and both kinds of nerve subcomplexes. -/
theorem cohomologyMap_eq_of_homotopy [T2Space X] [ParacompactSpace X] {f₀ f₁ : C(X, Y)}
    (F : f₀.Homotopy f₁) {A : Set X} {B : Set Y} (hF : ∀ t : I, ∀ x ∈ A, F (t, x) ∈ B)
    (h₀ : A ⊆ f₀ ⁻¹' B) (h₁ : A ⊆ f₁ ⁻¹' B) :
    cohomologyMap (G := PUnit.{1}) k M n f₀.continuous (fun _ _ => rfl) h₀ =
      cohomologyMap k M n f₁.continuous (fun _ _ => rfl) h₁ := by
  have hc : ∀ t : I, Continuous fun x : X => (t, x) := fun _ =>
    continuous_const.prodMk continuous_id
  have e : ∀ t : I, A ⊆ (fun x : X => (t, x)) ⁻¹' (F ⁻¹' B) := fun t x hx => hF t x hx
  have c : ∀ t : I, cohomologyMap (G := PUnit.{1}) k M n (F.continuous.comp (hc t))
      (fun _ _ => rfl) (e t) =
      cohomologyMap k M n F.continuous (fun _ _ => rfl) (subset_rfl : F ⁻¹' B ⊆ F ⁻¹' B) ≫
        cohomologyMap k M n (hc t) (fun _ _ => rfl) (e t) := fun t =>
    cohomologyMap_comp (hc t) (fun _ _ => rfl) F.continuous (fun _ _ => rfl) _ _ _ _ _
  have e₀ : ⇑f₀ = ⇑F ∘ fun x => ((0 : I), x) := funext fun x => (F.apply_zero x).symm
  have e₁ : ⇑f₁ = ⇑F ∘ fun x => ((1 : I), x) := funext fun x => (F.apply_one x).symm
  have hcg : ∀ {g g' : X → Y} (_ : g = g') (hg : Continuous g)
      (hge : ∀ (c : PUnit.{1}) x, g (c • x) = c • g x) (hAg : A ⊆ g ⁻¹' B)
      (hg' : Continuous g') (hge' : ∀ (c : PUnit.{1}) x, g' (c • x) = c • g' x)
      (hAg' : A ⊆ g' ⁻¹' B),
      cohomologyMap k M n hg hge hAg = cohomologyMap k M n hg' hge' hAg' := by
    rintro g _ rfl _ _ _ _ _ _
    rfl
  rw [hcg e₀ _ _ h₀ (F.continuous.comp (hc 0)) (fun _ _ => rfl) (e 0),
    hcg e₁ _ _ h₁ (F.continuous.comp (hc 1)) (fun _ _ => rfl) (e 1), c, c,
    cohomologyMap_prodMk_zero_eq_one k M n hF (e 0) (e 1)]

end Invariance

section Equivalences

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {R : Type v} [CommRing R]
  (k : NerveKind) (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **Homotopy equivalences of pairs induce isomorphisms** in Čech cohomology: for paracompact
Hausdorff spaces `X`, `Y`, maps of pairs `f : (X, A) → (Y, B)` and `g : (Y, B) → (X, A)`, and
homotopies `g ∘ f ≃ id` carrying `[0, 1] × A` into `A` and `f ∘ g ≃ id` carrying `[0, 1] × B`
into `B`, the map `f^*` is an isomorphism `Ȟⁿ(Y, B; M) ≅ Ȟⁿ(X, A; M)` with inverse `g^*`. -/
def cohomologyIsoOfHomotopyEquivPair [T2Space X] [ParacompactSpace X] [T2Space Y]
    [ParacompactSpace Y] (f : C(X, Y)) (g : C(Y, X)) {A : Set X} {B : Set Y}
    (hf : A ⊆ f ⁻¹' B) (hg : B ⊆ g ⁻¹' A) (F : (g.comp f).Homotopy (ContinuousMap.id X))
    (hF : ∀ t : I, ∀ x ∈ A, F (t, x) ∈ A) (G : (f.comp g).Homotopy (ContinuousMap.id Y))
    (hG : ∀ t : I, ∀ y ∈ B, G (t, y) ∈ B) :
    cohomology PUnit.{1} Y B M n k ≅ cohomology PUnit.{1} X A M n k where
  hom := cohomologyMap k M n f.continuous (fun _ _ => rfl) hf
  inv := cohomologyMap k M n g.continuous (fun _ _ => rfl) hg
  hom_inv_id := by
    rw [← cohomologyMap_comp g.continuous (fun _ _ => rfl) f.continuous (fun _ _ => rfl)
      (f.comp g).continuous (fun _ _ => rfl) hg hf fun y hy => hf (hg hy)]
    exact (cohomologyMap_eq_of_homotopy k M n G hG _ fun y hy => hy).trans
      (cohomologyMap_eq_id k M n _ _ rfl _)
  inv_hom_id := by
    rw [← cohomologyMap_comp f.continuous (fun _ _ => rfl) g.continuous (fun _ _ => rfl)
      (g.comp f).continuous (fun _ _ => rfl) hf hg fun x hx => hg (hf hx)]
    exact (cohomologyMap_eq_of_homotopy k M n F hF _ fun x hx => hx).trans
      (cohomologyMap_eq_id k M n _ _ rfl _)

/-- The isomorphism `Cech.cohomologyIsoOfHomotopyEquivPair` is the map of `f`. -/
@[simp]
theorem cohomologyIsoOfHomotopyEquivPair_hom [T2Space X] [ParacompactSpace X] [T2Space Y]
    [ParacompactSpace Y] (f : C(X, Y)) (g : C(Y, X)) {A : Set X} {B : Set Y}
    (hf : A ⊆ f ⁻¹' B) (hg : B ⊆ g ⁻¹' A) (F : (g.comp f).Homotopy (ContinuousMap.id X))
    (hF : ∀ t : I, ∀ x ∈ A, F (t, x) ∈ A) (G : (f.comp g).Homotopy (ContinuousMap.id Y))
    (hG : ∀ t : I, ∀ y ∈ B, G (t, y) ∈ B) :
    (cohomologyIsoOfHomotopyEquivPair k M n f g hf hg F hF G hG).hom =
      cohomologyMap k M n f.continuous (fun _ _ => rfl) hf :=
  rfl

/-- **Homotopy equivalences induce isomorphisms** in Čech cohomology: a homotopy equivalence
`e : X ≃ₕ Y` of paracompact Hausdorff spaces induces `e^* : Ȟⁿ(Y; M) ≅ Ȟⁿ(X; M)`. -/
def cohomologyIsoOfHomotopyEquiv [T2Space X] [ParacompactSpace X] [T2Space Y]
    [ParacompactSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    cohomology PUnit.{1} Y ∅ M n k ≅ cohomology PUnit.{1} X ∅ M n k :=
  cohomologyIsoOfHomotopyEquivPair k M n e.toFun e.invFun (empty_subset _) (empty_subset _)
    e.left_inv.some (fun _ _ h => h.elim) e.right_inv.some fun _ _ h => h.elim

/-- The isomorphism `Cech.cohomologyIsoOfHomotopyEquiv` is the map of the homotopy
equivalence. -/
@[simp]
theorem cohomologyIsoOfHomotopyEquiv_hom [T2Space X] [ParacompactSpace X] [T2Space Y]
    [ParacompactSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    (cohomologyIsoOfHomotopyEquiv k M n e).hom =
      cohomologyMap k M n e.toFun.continuous (fun _ _ => rfl) (empty_subset _) :=
  rfl

/-- **Deformation retracts**: for a paracompact Hausdorff space `X`, a subset `Z` with a
retraction `r : X → Z` (`r z = z` on `Z`) such that the inclusion after `r` is homotopic to the
identity by a homotopy carrying `[0, 1] × A` into `A`, with `r(A) ⊆ A`, the inclusion
`(Z, Z ∩ A) → (X, A)` induces isomorphisms `Ȟⁿ(X, A; M) ≅ Ȟⁿ(Z, Z ∩ A; M)`. The space `Z` need
not be paracompact. -/
theorem isIso_cohomologyMap_of_deformationRetract [T2Space X] [ParacompactSpace X] {Z A : Set X}
    (r : C(X, Z)) (hr : ∀ z : Z, r z = z)
    (F : ((⟨Subtype.val, continuous_subtype_val⟩ : C(Z, X)).comp r).Homotopy
      (ContinuousMap.id X))
    (hrA : ∀ x ∈ A, (r x : X) ∈ A) (hF : ∀ t : I, ∀ x ∈ A, F (t, x) ∈ A) :
    IsIso (cohomologyMap (G := PUnit.{1}) k M n continuous_subtype_val (fun _ _ => rfl)
      (subset_rfl : ((Subtype.val ⁻¹' A : Set Z)) ⊆ Subtype.val ⁻¹' A)) := by
  have hrA' : A ⊆ r ⁻¹' (Subtype.val ⁻¹' A) := hrA
  have hrZ : (Subtype.val ⁻¹' A : Set Z) ⊆ (r ∘ Subtype.val) ⁻¹' (Subtype.val ⁻¹' A) :=
    fun z (hz : (z : X) ∈ A) => show ((r z : Z) : X) ∈ A by rw [hr z]; exact hz
  refine ⟨cohomologyMap k M n r.continuous (fun _ _ => rfl) hrA', ?_, ?_⟩
  · rw [← cohomologyMap_comp r.continuous (fun _ _ => rfl) continuous_subtype_val
      (fun _ _ => rfl) (continuous_subtype_val.comp r.continuous) (fun _ _ => rfl) hrA' subset_rfl
      hrA']
    exact (cohomologyMap_eq_of_homotopy k M n F hF _ fun x hx => hx).trans
      (cohomologyMap_eq_id k M n _ _ rfl _)
  · rw [← cohomologyMap_comp continuous_subtype_val (fun _ _ => rfl) r.continuous
      (fun _ _ => rfl) (r.continuous.comp continuous_subtype_val) (fun _ _ => rfl) subset_rfl hrA'
      hrZ]
    exact cohomologyMap_eq_id k M n _ _ (funext hr) _

end Equivalences

end TopComb.Cech
