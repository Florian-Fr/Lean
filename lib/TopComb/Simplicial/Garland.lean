module

public import TopComb.Simplicial.Homology.SetChains
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic

@[expose] public section

/-!
# Garland's method

The theorem of Garland in the form of Ballmann–Świątkowski: if every face of dimension `d - 1`
of a simplicial complex lies in a face of dimension `d`, and the graph of the link of every face of
dimension `d - 2` has spectral gap larger than `1 - 1/d`, then `H̃_{d-1}(X; ℚ) = 0`
(Theorem 6 of arXiv:2210.11316, after H. Garland, *Ann. of Math.* 97 (1973), and W. Ballmann,
J. Świątkowski, *Geom. Funct. Anal.* 7 (1997)).

The spectral gap of a finite graph is defined variationally (`Spectral.gap`): it is the infimum of
the Rayleigh quotients `∑_{uv ∈ E} (f u - f v)² / ∑_v deg v · f v²` over the nonzero functions `f`
with `∑_v deg v · f v = 0`, which is the second smallest eigenvalue of the normalized Laplacian
`I - D^{-1/2} A D^{-1/2}` of a graph without isolated vertices. The proofs only use the inequality
`Spectral.HasGap G μ`: `μ · ∑ deg · f² ≤ ∑_{uv ∈ E} (f u - f v)²` for every such `f`.

* `Spectral.deg`, `Spectral.energy`, `Spectral.degNormSq`, `Spectral.HasGap`, `Spectral.gap`;
* `SetChain.linkGraph S σ`: the graph of the link of `σ` in a complex `S`;
* `SetChain.garland_cocycle`: under these hypotheses every real `(d-1)`-cocycle is a coboundary;
* `SetChain.garland`: `H̃_{d-1}(S; ℚ) = 0` (`SetChain.HZero`).

The proof is the local-to-global argument of Ballmann–Świątkowski. A real cocycle `φ` is changed
by a coboundary into a cocycle `h` orthogonal to all coboundaries for the inner product weighted by
the number of top faces containing a face. The localizations `h_σ(v) = ±h(σ ∪ {v})` to the links
of the faces `σ` of dimension `d - 2` then have weighted mean zero, the sum of their weighted norms
is `d · ‖h‖²` and the sum of their energies is `(d - 1) ‖h‖² + ‖δh‖²`. The spectral gap gives
`(d - 1) ‖h‖² ≥ μ d ‖h‖²` with `μ > 1 - 1/d`, so `h = 0`.
-/

noncomputable section

open Finset

namespace TopComb

/-! ### The spectral gap of a finite graph -/

namespace Spectral

variable {W : Type*} [Fintype W] (G : SimpleGraph W)

open Classical in
/-- The degree of a vertex, as a real number. -/
def deg (v : W) : ℝ := ∑ u, if G.Adj v u then (1 : ℝ) else 0

open Classical in
/-- The energy `∑_{uv ∈ E} (f u - f v)²` of a function on the vertices (the sum over ordered
adjacent pairs, halved). -/
def energy (f : W → ℝ) : ℝ := (∑ u, ∑ v, if G.Adj u v then (f u - f v) ^ 2 else 0) / 2

/-- The degree-weighted squared norm `∑_v deg v · f v²`. -/
def degNormSq (f : W → ℝ) : ℝ := ∑ v, deg G v * f v ^ 2

/-- `G` has spectral gap at least `μ`: `μ · ∑ deg · f² ≤ ∑_{uv ∈ E} (f u - f v)²` for every
function `f` with `∑_v deg v · f v = 0`. -/
def HasGap (μ : ℝ) : Prop :=
  ∀ f : W → ℝ, ∑ v, deg G v * f v = 0 → μ * degNormSq G f ≤ energy G f

/-- The spectral gap `λ₂` of a finite graph, defined variationally: the infimum of
`energy f / degNormSq f` over the functions `f` with `∑_v deg v · f v = 0` and
`degNormSq f ≠ 0` (and `0` if there is none). -/
def gap : ℝ :=
  sInf {r | ∃ f : W → ℝ, ∑ v, deg G v * f v = 0 ∧ degNormSq G f ≠ 0 ∧
    r = energy G f / degNormSq G f}

theorem deg_nonneg (v : W) : 0 ≤ deg G v :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem energy_nonneg (f : W → ℝ) : 0 ≤ energy G f :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> positivity) zero_le_two

theorem degNormSq_nonneg (f : W → ℝ) : 0 ≤ degNormSq G f :=
  Finset.sum_nonneg fun v _ => mul_nonneg (deg_nonneg G v) (sq_nonneg _)

theorem HasGap.mono {G : SimpleGraph W} {μ ν : ℝ} (h : HasGap G μ) (hνμ : ν ≤ μ) :
    HasGap G ν := fun f hf =>
  (mul_le_mul_of_nonneg_right hνμ (degNormSq_nonneg G f)).trans (h f hf)

/-- A graph has spectral gap at least `Spectral.gap G`. -/
theorem hasGap_gap : HasGap G (gap G) := by
  intro f hf
  rcases (degNormSq_nonneg G f).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact energy_nonneg G f
  · have hle : gap G ≤ energy G f / degNormSq G f := by
      refine csInf_le ⟨0, ?_⟩ ⟨f, hf, hpos.ne', rfl⟩
      rintro _ ⟨g, _, _, rfl⟩
      exact div_nonneg (energy_nonneg G g) (degNormSq_nonneg G g)
    rwa [le_div_iff₀ hpos] at hle

/-- `HasGap G μ` holds exactly for `μ ≤ Spectral.gap G`, provided some admissible `f` exists. -/
theorem hasGap_iff_le_gap {μ : ℝ}
    (hex : ∃ f : W → ℝ, ∑ v, deg G v * f v = 0 ∧ degNormSq G f ≠ 0) :
    HasGap G μ ↔ μ ≤ gap G := by
  refine ⟨fun h => ?_, fun h => (hasGap_gap G).mono h⟩
  obtain ⟨f, hf, hne⟩ := hex
  refine le_csInf ⟨_, f, hf, hne, rfl⟩ ?_
  rintro _ ⟨g, hg, hgne, rfl⟩
  rw [le_div_iff₀ (lt_of_le_of_ne (degNormSq_nonneg G g) (Ne.symm hgne))]
  exact h g hg

end Spectral

namespace SetChain

variable {α : Type*} [LinearOrder α]

/-- The graph of the link of `σ` in a complex `S`: two distinct vertices `u`, `v` outside `σ` are
adjacent iff `σ ∪ {u, v} ∈ S`. Vertices outside the link are isolated. -/
def linkGraph (S : Set (Finset α)) (σ : Finset α) : SimpleGraph α where
  Adj u v := u ≠ v ∧ u ∉ σ ∧ v ∉ σ ∧ insert u (insert v σ) ∈ S
  symm := ⟨fun _ _ ⟨h1, h2, h3, h4⟩ => ⟨Ne.symm h1, h3, h2, by rwa [Finset.insert_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable [Fintype α]

/-- The faces of `S` with `n` vertices, as a finite set. -/
def facesFin (S : Set (Finset α)) (n : ℕ) : Finset (Finset α) := by
  classical exact univ.filter (fun t => t ∈ S ∧ t.card = n)

omit [LinearOrder α] in
theorem mem_facesFin {S : Set (Finset α)} {n : ℕ} {t : Finset α} :
    t ∈ facesFin S n ↔ t ∈ S ∧ t.card = n := by
  classical
  simp [facesFin]

open scoped Classical in
/-- Sums over the edges of the link of a face `σ` with `k` vertices are sums over the top faces
`t ⊇ σ` with `k + 2` vertices: an edge `uv` of the link corresponds to `t = σ ∪ {u, v}`. -/
theorem link_sum {S : Set (Finset α)} {k : ℕ} {σ : Finset α} (hσ : σ.card = k)
    (F : α → α → ℝ) :
    ∑ v, ∑ u, (if (linkGraph S σ).Adj v u then F v u else 0) =
      ∑ t ∈ facesFin S (k + 2), ∑ v ∈ t, ∑ u ∈ t.erase v,
        (if (t.erase v).erase u = σ then F v u else 0) := by
  have hcond : ∀ (t : Finset α) (v u : α),
      (t ∈ S ∧ t.card = k + 2 ∧ v ∈ t ∧ u ∈ t.erase v ∧ (t.erase v).erase u = σ) ↔
        ((linkGraph S σ).Adj v u ∧ t = insert v (insert u σ)) := by
    intro t v u
    constructor
    · rintro ⟨htS, -, hv, hu, rfl⟩
      have hu' := Finset.mem_erase.1 hu
      refine ⟨⟨Ne.symm hu'.1, by simp, by simp, ?_⟩, ?_⟩
      · rw [Finset.insert_erase hu, Finset.insert_erase hv]; exact htS
      · rw [Finset.insert_erase hu, Finset.insert_erase hv]
    · rintro ⟨⟨hvu, hvσ, huσ, hS⟩, rfl⟩
      have hv' : v ∉ insert u σ := by simp [hvu, hvσ]
      refine ⟨hS, ?_, by simp, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hv', Finset.card_insert_of_notMem huσ, hσ]
      · simp [Finset.mem_erase, Ne.symm hvu]
      · rw [Finset.erase_insert hv', Finset.erase_insert huσ]
  have hR : ∀ t : Finset α, (∑ v ∈ t, ∑ u ∈ t.erase v,
      (if (t.erase v).erase u = σ then F v u else 0)) =
      ∑ v, ∑ u, if (v ∈ t ∧ u ∈ t.erase v ∧ (t.erase v).erase u = σ) then F v u else 0 := by
    intro t
    rw [← Finset.sum_subset (Finset.subset_univ t)]
    · refine Finset.sum_congr rfl fun v hv => ?_
      rw [← Finset.sum_subset (Finset.subset_univ (t.erase v))]
      · refine Finset.sum_congr rfl fun u hu => ?_
        simp [hv, hu]
      · intro u _ hu
        simp [hu]
    · intro v _ hv
      refine Finset.sum_eq_zero fun u _ => ?_
      simp [hv]
  simp_rw [hR]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hA : (linkGraph S σ).Adj v u
  · rw [ite_eq_left hA, Finset.sum_eq_single (insert v (insert u σ))]
    · rw [ite_eq_left]
      have := (hcond (insert v (insert u σ)) v u).2 ⟨hA, rfl⟩
      exact ⟨this.2.2.1, this.2.2.2⟩
    · intro t ht hne
      rw [ite_eq_right]
      rintro ⟨hv, hu, he⟩
      exact hne ((hcond t v u).1 ⟨(mem_facesFin.1 ht).1, (mem_facesFin.1 ht).2, hv, hu, he⟩).2
    · intro hn
      exfalso; apply hn
      have := (hcond (insert v (insert u σ)) v u).2 ⟨hA, rfl⟩
      exact mem_facesFin.2 ⟨this.1, this.2.1⟩
  · rw [ite_eq_right hA]
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [ite_eq_right]
    rintro ⟨hv, hu, he⟩
    exact hA ((hcond t v u).1 ⟨(mem_facesFin.1 ht).1, (mem_facesFin.1 ht).2, hv, hu, he⟩).1

open scoped Classical in
/-- `link_sum`, summed over the faces `σ` of `S` with `k` vertices. -/
theorem link_sum_total {S : Set (Finset α)} (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {k : ℕ}
    (F : Finset α → α → α → ℝ) :
    ∑ σ ∈ facesFin S k, ∑ v, ∑ u, (if (linkGraph S σ).Adj v u then F σ v u else 0) =
      ∑ t ∈ facesFin S (k + 2), ∑ v ∈ t, ∑ u ∈ t.erase v, F ((t.erase v).erase u) v u := by
  rw [Finset.sum_congr rfl fun σ hσ => link_sum (mem_facesFin.1 hσ).2 (F σ)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.sum_ite_eq, ite_eq_left]
  obtain ⟨htS, htc⟩ := mem_facesFin.1 ht
  refine mem_facesFin.2 ⟨hS t htS _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)),
    ?_⟩
  rw [Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hv, htc]
  rfl

omit [Fintype α] in
private theorem insert_erase_erase {t : Finset α} {u v : α} (hv : v ∈ t) (huv : u ≠ v) :
    insert v ((t.erase v).erase u) = t.erase u := by
  rw [Finset.erase_right_comm, Finset.insert_erase (Finset.mem_erase.2 ⟨Ne.symm huv, hv⟩)]

omit [Fintype α] in
/-- Exchanging the two indices of a sum over ordered pairs of distinct elements of `t`. -/
private theorem sum_offDiag_comm {M : Type*} [AddCommMonoid M] (t : Finset α) (g : α → α → M) :
    ∑ v ∈ t, ∑ u ∈ t.erase v, g v u = ∑ u ∈ t, ∑ v ∈ t.erase u, g v u := by
  classical
  have h : ∀ (w : α) (G : α → M), ∑ x ∈ t.erase w, G x = ∑ x ∈ t, if x ≠ w then G x else 0 := by
    intro w G
    rw [← Finset.sum_filter, Finset.filter_ne']
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : u = v
  · subst huv; simp
  · rw [ite_eq_left (Ne.symm huv), ite_eq_left huv]

omit [Fintype α] in
/-- `∑_{v ≠ u ∈ t} (a u + a v)² = 2 (|t| - 2) ∑ a² + 2 (∑ a)²`. -/
private theorem sum_offDiag_sq (t : Finset α) (a : α → ℝ) :
    ∑ v ∈ t, ∑ u ∈ t.erase v, (a u + a v) ^ 2 =
      2 * ((t.card : ℝ) - 2) * ∑ x ∈ t, a x ^ 2 + 2 * (∑ x ∈ t, a x) ^ 2 := by
  classical
  have h1 : ∀ v ∈ t, ∑ u ∈ t.erase v, (a u + a v) ^ 2 =
      (∑ u ∈ t, a u ^ 2) + 2 * a v * (∑ u ∈ t, a u) + t.card * a v ^ 2 - 4 * a v ^ 2 := by
    intro v hv
    rw [Finset.sum_erase_eq_sub hv]
    have e : ∀ u, (a u + a v) ^ 2 = a u ^ 2 + (2 * a v) * a u + a v ^ 2 := fun u => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl h1]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- An identity of signs used for the energy of the localized cochains. -/
private theorem sq_sub_eq_sq_add {A B C D x y : ℝ} (hA : A ^ 2 = 1) (hC : C ^ 2 = 1)
    (hD : D ^ 2 = 1) (h : A * B = -(C * D)) : (B * x - D * y) ^ 2 = (A * x + C * y) ^ 2 := by
  have hB : B = -(A * C * D) := by linear_combination (-B) * hA + A * h
  subst hB
  linear_combination (A ^ 2 * C ^ 2 * x ^ 2 + 2 * A * C * x * y + y ^ 2) * hD +
    (A ^ 2 * x ^ 2 - y ^ 2) * hC

omit [Fintype α] in
theorem sgn_sq_real (s : Finset α) (v : α) : sgn ℝ s v ^ 2 = 1 := by
  rw [sq]; exact sgn_sq ℝ s v

omit [LinearOrder α] [Fintype α] in
theorem eval_single_one (χ : Finset α → ℝ) (s : Finset α) : eval χ (Finsupp.single s 1) = χ s := by
  rw [eval_single, Rat.cast_one, one_mul]

omit [Fintype α] in
/-- `δ ∘ δ = 0` on real cochains. -/
theorem cobd_cobd (ψ : Finset α → ℝ) (t : Finset α) : cobd (cobd ψ) t = 0 := by
  rw [← eval_single_one (cobd (cobd ψ)) t, ← eval_bd, ← eval_bd, bd_bd, map_zero]

/-- The orthogonal decomposition behind Garland's method: every real cochain differs by a
coboundary from a cochain orthogonal to all coboundaries, for the inner product
`⟨g₁, g₂⟩ = ∑_{t ∈ T} ∑_{u ∈ t} g₁(t ∖ u) g₂(t ∖ u)`. -/
theorem exists_orth (T : Finset (Finset α)) (φ : Finset α → ℝ) :
    ∃ ψ : Finset α → ℝ, ∀ χ : Finset α → ℝ,
      ∑ t ∈ T, ∑ u ∈ t, cobd χ (t.erase u) * (φ (t.erase u) - cobd ψ (t.erase u)) = 0 := by
  classical
  let C : (Finset α → ℝ) →ₗ[ℝ] (Finset α → ℝ) :=
    LinearMap.pi fun s => ∑ v ∈ s, sgn ℝ s v • LinearMap.proj (s.erase v)
  have hC : ∀ ψ s, C ψ s = cobd ψ s := by
    intro ψ s
    simp [C, cobd, smul_eq_mul]
  let J0 : (Finset α → ℝ) →ₗ[ℝ] (Finset α × α → ℝ) :=
    LinearMap.pi fun p => if p.1 ∈ T ∧ p.2 ∈ p.1 then LinearMap.proj (p.1.erase p.2) else 0
  have hJ0 : ∀ g p, J0 g p = if p.1 ∈ T ∧ p.2 ∈ p.1 then g (p.1.erase p.2) else 0 := by
    intro g p
    simp only [J0, LinearMap.pi_apply]
    split_ifs <;> simp
  let J : (Finset α → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Finset α × α) :=
    (WithLp.linearEquiv 2 ℝ (Finset α × α → ℝ)).symm.toLinearMap ∘ₗ J0
  have hinner : ∀ g₁ g₂, inner ℝ (J g₁) (J g₂) =
      ∑ t ∈ T, ∑ u ∈ t, g₁ (t.erase u) * g₂ (t.erase u) := by
    intro g₁ g₂
    simp only [PiLp.inner_apply, J, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, WithLp.linearEquiv_symm_apply,
      RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [← Finset.sum_subset (Finset.subset_univ t)]
      · refine Finset.sum_congr rfl fun u hu => ?_
        simp [hJ0, ht, hu, mul_comm]
      · intro u _ hu
        simp [hJ0, hu]
    · intro t _ ht
      refine Finset.sum_eq_zero fun u _ => ?_
      simp [hJ0, ht]
  let K := LinearMap.range (J ∘ₗ C)
  obtain ⟨ψ, hψ⟩ : K.starProjection (J φ) ∈ K := by
    rw [Submodule.starProjection_apply]
    exact SetLike.coe_mem _
  refine ⟨ψ, fun χ => ?_⟩
  have horth := K.sub_starProjection_mem_orthogonal (J φ)
  rw [← hψ] at horth
  have h0 := Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self (J ∘ₗ C) χ) horth
  rw [show J φ - (J ∘ₗ C) ψ = J (φ - C ψ) by rw [map_sub]; rfl,
    show (J ∘ₗ C) χ = J (C χ) from rfl, hinner] at h0
  simpa [hC] using h0

open scoped Classical in
theorem degNormSq_linkGraph (S : Set (Finset α)) (σ : Finset α) (f : α → ℝ) :
    Spectral.degNormSq (linkGraph S σ) f =
      ∑ v, ∑ u, if (linkGraph S σ).Adj v u then f v ^ 2 else 0 := by
  simp only [Spectral.degNormSq, Spectral.deg, Finset.sum_mul, ite_mul, one_mul, zero_mul]

open scoped Classical in
theorem degSum_linkGraph (S : Set (Finset α)) (σ : Finset α) (f : α → ℝ) :
    ∑ v, Spectral.deg (linkGraph S σ) v * f v =
      ∑ v, ∑ u, if (linkGraph S σ).Adj v u then f v else 0 := by
  simp only [Spectral.deg, Finset.sum_mul, ite_mul, one_mul, zero_mul]

open scoped Classical in
theorem energy_linkGraph (S : Set (Finset α)) (σ : Finset α) (f : α → ℝ) :
    Spectral.energy (linkGraph S σ) f =
      (∑ v, ∑ u, if (linkGraph S σ).Adj v u then (f v - f u) ^ 2 else 0) / 2 := by
  simp only [Spectral.energy]

/-- **Garland's method**, cohomological form, with `d = k + 1`: if every face of `S` with
`k + 1` vertices lies in a face with `k + 2` vertices, and the link graph of every face with `k`
vertices has spectral gap larger than `1 - 1/(k + 1)`, then every real cocycle on the faces with
`k + 1` vertices is a coboundary. -/
theorem garland_cocycle (S : Set (Finset α)) (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (k : ℕ)
    (hpure : ∀ s ∈ S, s.card = k + 1 → ∃ t ∈ S, s ⊆ t ∧ t.card = k + 2)
    (hgap : ∀ σ ∈ S, σ.card = k →
      ∃ μ : ℝ, (k : ℝ) / (k + 1) < μ ∧ Spectral.HasGap (linkGraph S σ) μ)
    (φ : Finset α → ℝ) (hφ : ∀ t ∈ S, t.card = k + 2 → cobd φ t = 0) :
    ∃ ψ : Finset α → ℝ, ∀ s ∈ S, s.card = k + 1 → φ s = cobd ψ s := by
  classical
  obtain ⟨ψ, horth⟩ := exists_orth (facesFin S (k + 2)) φ
  refine ⟨ψ, ?_⟩
  set h : Finset α → ℝ := fun s => φ s - cobd ψ s with hh
  -- `h` is a cocycle
  have hcoc : ∀ t ∈ facesFin S (k + 2), cobd h t = 0 := by
    intro t ht
    have : cobd h t = cobd φ t - cobd (cobd ψ) t := by
      simp only [cobd, hh, mul_sub, Finset.sum_sub_distrib]
    rw [this, hφ t (mem_facesFin.1 ht).1 (mem_facesFin.1 ht).2, cobd_cobd, sub_zero]
  -- the localizations of `h` to the links of the faces with `k` vertices
  set f : Finset α → α → ℝ := fun σ v => sgn ℝ (insert v σ) v * h (insert v σ) with hf
  set N := ∑ t ∈ facesFin S (k + 2), ∑ u ∈ t, h (t.erase u) ^ 2 with hN
  have hloc : ∀ t ∈ facesFin S (k + 2), ∀ v ∈ t, ∀ u ∈ t.erase v,
      f ((t.erase v).erase u) v = sgn ℝ (t.erase u) v * h (t.erase u) := by
    intro t _ v hv u hu
    simp only [hf, insert_erase_erase hv (Finset.mem_erase.1 hu).1]
  -- the weighted norms
  have hA : ∑ σ ∈ facesFin S k, Spectral.degNormSq (linkGraph S σ) (f σ) = (k + 1) * N := by
    simp only [degNormSq_linkGraph]
    rw [link_sum_total hS (fun σ v _ => f σ v ^ 2), hN, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htc := (mem_facesFin.1 ht).2
    rw [Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun u hu => by
      rw [hloc t ht v hv u hu, mul_pow, sgn_sq_real, one_mul], sum_offDiag_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem hu, htc, nsmul_eq_mul]
    push_cast; ring
  -- the energies
  have hB : ∑ σ ∈ facesFin S k, Spectral.energy (linkGraph S σ) (f σ) = k * N := by
    simp only [energy_linkGraph]
    rw [← Finset.sum_div, link_sum_total hS (fun σ v u => (f σ v - f σ u) ^ 2), hN,
      Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htc := (mem_facesFin.1 ht).2
    have e : ∀ v ∈ t, ∀ u ∈ t.erase v, (f ((t.erase v).erase u) v - f ((t.erase v).erase u) u) ^ 2
        = (sgn ℝ t u * h (t.erase u) + sgn ℝ t v * h (t.erase v)) ^ 2 := by
      intro v hv u hu
      obtain ⟨huv, hut⟩ := Finset.mem_erase.1 hu
      rw [hloc t ht v hv u hu, Finset.erase_right_comm,
        show f ((t.erase u).erase v) u = sgn ℝ (t.erase v) u * h (t.erase v) by
          simp only [hf, insert_erase_erase hut (Ne.symm huv)]]
      exact sq_sub_eq_sq_add (sgn_sq_real _ _) (sgn_sq_real _ _) (sgn_sq_real _ _)
        (sgn_mul_sgn_erase ℝ hut hv huv)
    rw [Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun u hu => e v hv u hu,
      sum_offDiag_sq t (fun x => sgn ℝ t x * h (t.erase x)), htc]
    have hc := hcoc t ht
    simp only [cobd] at hc
    rw [hc]
    simp only [mul_pow, sgn_sq_real, one_mul]
    push_cast; ring
  -- the localizations have weighted mean zero
  have hC : ∀ σ ∈ facesFin S k, ∑ v, Spectral.deg (linkGraph S σ) v * f σ v = 0 := by
    intro σ hσ
    rw [degSum_linkGraph, link_sum (mem_facesFin.1 hσ).2]
    have ho := horth (fun s => if s = σ then 1 else 0)
    simp only [cobd, mul_ite, mul_one, mul_zero, Finset.sum_mul] at ho
    refine Eq.trans ?_ ho
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [sum_offDiag_comm]
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    have hvu := Finset.ne_of_mem_erase hv
    have hvt := Finset.mem_of_mem_erase hv
    rw [Finset.erase_right_comm]
    split_ifs with he
    · rw [← he, Finset.erase_right_comm,
        hloc t ht v hvt u (Finset.mem_erase.2 ⟨Ne.symm hvu, hu⟩)]
      simp only [hh, cobd]
    · rw [zero_mul]
  -- the spectral gap forces `N = 0`
  have hN0 : N = 0 := by
    have hk : (k : ℝ) / (k + 1) * (k + 1) = k := by field_simp
    have hterm : ∀ σ ∈ facesFin S k, 0 ≤ Spectral.energy (linkGraph S σ) (f σ) -
          (k : ℝ) / (k + 1) * Spectral.degNormSq (linkGraph S σ) (f σ) ∧
        (0 < Spectral.degNormSq (linkGraph S σ) (f σ) → 0 < Spectral.energy (linkGraph S σ) (f σ)
          - (k : ℝ) / (k + 1) * Spectral.degNormSq (linkGraph S σ) (f σ)) := by
      intro σ hσ
      obtain ⟨μ, hμ, hgapσ⟩ := hgap σ (mem_facesFin.1 hσ).1 (mem_facesFin.1 hσ).2
      have h1 := hgapσ (f σ) (hC σ hσ)
      have h2 := Spectral.degNormSq_nonneg (linkGraph S σ) (f σ)
      constructor
      · nlinarith
      · intro hpos; nlinarith
    have hsum : ∑ σ ∈ facesFin S k, (Spectral.energy (linkGraph S σ) (f σ) -
        (k : ℝ) / (k + 1) * Spectral.degNormSq (linkGraph S σ) (f σ)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hA, hB, ← mul_assoc, hk, sub_self]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun σ hσ => (hterm σ hσ).1] at hsum
    have hns : ∑ σ ∈ facesFin S k, Spectral.degNormSq (linkGraph S σ) (f σ) = 0 := by
      refine Finset.sum_eq_zero fun σ hσ => ?_
      rcases (Spectral.degNormSq_nonneg (linkGraph S σ) (f σ)).eq_or_lt with h0 | hpos
      · exact h0.symm
      · exact absurd (hsum σ hσ) ((hterm σ hσ).2 hpos).ne'
    rw [hA] at hns
    have : (0 : ℝ) < k + 1 := by positivity
    nlinarith
  -- conclusion
  intro s hsS hsc
  obtain ⟨t, htS, hst, htc⟩ := hpure s hsS hsc
  have hcard : (t \ s).card = 1 := by
    rw [Finset.card_sdiff_of_subset hst, htc, hsc]
    omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hcard
  have hut : u ∈ t := (Finset.mem_sdiff.1 (hu ▸ Finset.mem_singleton_self u)).1
  have hus : u ∉ s := (Finset.mem_sdiff.1 (hu ▸ Finset.mem_singleton_self u)).2
  have hts : t.erase u = s := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
    · exact Finset.mem_erase.2 ⟨fun h => hus (h ▸ hx), hst hx⟩
    · rw [Finset.card_erase_of_mem hut, htc, hsc]
      omega
  have ht : t ∈ facesFin S (k + 2) := mem_facesFin.2 ⟨htS, htc⟩
  have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
    Finset.sum_nonneg fun u _ => sq_nonneg (h (t.erase u))).1 hN0 t ht
  rw [Finset.sum_eq_zero_iff_of_nonneg fun u _ => sq_nonneg (h (t.erase u))] at hsq
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (hsq u hut)
  rw [hts] at this
  simp only [hh] at this
  linarith

/-- **Garland's method** (Ballmann–Świątkowski; Theorem 6 of arXiv:2210.11316), with the
spectral gap as the inequality `Spectral.HasGap`: let `S` be a family of finite sets closed under
subsets and `d ≥ 1`. If every face of `S` with `d` vertices lies in a face with `d + 1` vertices,
and the graph of the link of every face with `d - 1` vertices has spectral gap larger than
`1 - 1/d`, then `H̃_{d-1}(S; ℚ) = 0`. -/
theorem garland (S : Set (Finset α)) (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (d : ℕ) (hd : 1 ≤ d)
    (hpure : ∀ s ∈ S, s.card = d → ∃ t ∈ S, s ⊆ t ∧ t.card = d + 1)
    (hgap : ∀ σ ∈ S, σ.card = d - 1 →
      ∃ μ : ℝ, 1 - 1 / (d : ℝ) < μ ∧ Spectral.HasGap (linkGraph S σ) μ) :
    HZero ℚ S (d - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hgap ⊢
  refine hZero_rat_of_cocycle_real S k (garland_cocycle S hS k hpure (fun σ hσ hσc => ?_))
  obtain ⟨μ, hμ, hg⟩ := hgap σ hσ hσc
  refine ⟨μ, ?_, hg⟩
  have : (k : ℝ) / (k + 1) = 1 - 1 / ((k + 1 : ℕ) : ℝ) := by
    push_cast; field_simp; ring
  rw [this]; exact hμ

/-- **Theorem 6 of arXiv:2210.11316** (Garland, Ballmann–Świątkowski), with the variational
spectral gap `Spectral.gap`: if every face of `S` of dimension at most `d` lies in a face of
dimension `d`, and the graph of the link of every face of dimension `d - 2` has spectral gap
larger than `1 - 1/d`, then `H̃_{d-1}(S; ℚ) = 0`. -/
theorem garland_gap (S : Set (Finset α)) (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (d : ℕ) (hd : 1 ≤ d)
    (hpure : ∀ s ∈ S, s.card ≤ d + 1 → ∃ t ∈ S, s ⊆ t ∧ t.card = d + 1)
    (hgap : ∀ σ ∈ S, σ.card = d - 1 → 1 - 1 / (d : ℝ) < Spectral.gap (linkGraph S σ)) :
    HZero ℚ S (d - 1) :=
  garland S hS d hd (fun s hs hsc => hpure s hs (by omega))
    (fun σ hσ hσc => ⟨_, hgap σ hσ hσc, Spectral.hasGap_gap _⟩)

end SetChain

end TopComb
