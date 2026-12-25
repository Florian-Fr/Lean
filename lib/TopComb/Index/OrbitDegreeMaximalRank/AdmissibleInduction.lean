module

public import TopComb.Index.OrbitDegree.OrbitInduction
public import TopComb.Index.OrbitDegreeMaximalRank.AdmissibleChange

/-!
# Differences of invariants of admissible maps as sums over orbits

Let a finite group `Γ` act on a compact space `X` and by linear isometries on `W`, with subspaces
`C x` of `W` as in `TopComb.Index.OrbitDegreeMaximalRank.AdmissibleMaps`, and let `d i` be
integral invariants of the admissible maps from `X` to the unit sphere of `W`, which do not change
under admissible homotopies without zeros. If the change of the invariants under the homotopies in
standard form near an orbit is the product of an integer and of a number `κ a i`, where the integer
does not depend on `i`, then the differences of the invariants of two admissible maps are for all
`i` at once given by finitely many orbits with integral multiplicities.

The strata of `X` are described by a function `ν : X → ℕ` which is larger on smaller strata.

* `TopComb.OrbitDegreeMaximalRank.AdmissibleRelated`: homotopies in `W` without zeros on a set;
* `TopComb.OrbitDegreeMaximalRank.HasLocalChange`: the local data at a point;
* `TopComb.OrbitDegreeMaximalRank.exists_sub_eq_sum_orbits`: the formula.

The induction over the strata is that of `TopComb.OrbitDegree.exists_degree_sub_eq_sum_orbits`.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction

namespace TopComb.OrbitDegreeMaximalRank

open OrbitDegree

local notation "I" => unitInterval

variable {Γ : Type*} [Group Γ] {X W : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MulAction Γ X] [ContinuousConstSMul Γ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Two maps to the unit sphere of `W` are related on a set `N` if there is an admissible homotopy
between them with values in the vector space `W` which has no zeros on `N`. -/
def AdmissibleRelated (σ : Γ →* (W ≃ₗᵢ[ℝ] W)) (C : X → Submodule ℝ W) (N : Set X)
    (φ ψ : C(X, sphere (0 : W) 1)) : Prop :=
  ∃ F : C(X × I, W), IsAdmissible σ C F ∧ (∀ x, F (x, 0) = φ x) ∧
    (∀ x, F (x, 1) = ψ x) ∧ ∀ x ∈ N, ∀ s, F (x, s) ≠ 0

variable {σ : Γ →* (W ≃ₗᵢ[ℝ] W)} {C : X → Submodule ℝ W} {ι : Type*}

/-- **The local data at a point `a`** for invariants `d i` of admissible maps and a function `ν`
which describes the strata: there are a linear tube at `a` and a subspace `P` of the directions
along the stratum of `a`, and either the dimension of `P × ℝ` is less than that of `C a` and `κ` is
zero, or there is a normal model at `a`, and the homotopies in standard form with the map `b` change
the invariants `d i` by the products of an integer, which depends only on `b`, and of `κ i`. -/
def HasLocalChange (σ : Γ →* (W ≃ₗᵢ[ℝ] W)) (C : X → Submodule ℝ W) (ν : X → ℕ)
    (d : ι → ∀ ψ : C(X, sphere (0 : W) 1), IsAdmissibleSphereMap σ C ψ → ℤ) (a : X)
    (κ : ι → ℤ) : Prop :=
  ∃ (S : Type) (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℝ S) (_ : FiniteDimensional ℝ S)
    (τ : LinearTube X S (stabilizer Γ a) a) (P : Submodule ℝ S), τ.IsTube ∧ Directions σ C τ P ∧
    (∀ t, ν a ≤ ν (τ.e t) ↔ t ∈ P) ∧
    ((finrank ℝ P + 1 < finrank ℝ (C a) ∧ κ = 0) ∨
      ∃ D : AdmissibleModel σ C τ P, ∀ b : C(P × ℝ, P × ℝ), IsCompact (b ⁻¹' {0}) →
        ∃ c : ℤ, ∀ (ψ ψ' : C(X, sphere (0 : W) 1)) (hψ : IsAdmissibleSphereMap σ C ψ)
          (hψ' : IsAdmissibleSphereMap σ C ψ'), StandardHomotopy D b ψ ψ' →
            ∀ i, d i ψ hψ - d i ψ' hψ' = c * κ i)

variable [Finite Γ] {ν : X → ℕ}
  {d : ι → ∀ ψ : C(X, sphere (0 : W) 1), IsAdmissibleSphereMap σ C ψ → ℤ}

omit [CompactSpace X] in
/-- The step of the induction for one ball in the directions along the stratum. -/
private theorem exists_related_union {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] {a : X} {τ : LinearTube X S (stabilizer Γ a) a} {P : Submodule ℝ S}
    (hτ : τ.IsTube) (hP : Directions σ C τ P) {κ : ι → ℤ}
    (hκ : (finrank ℝ P + 1 < finrank ℝ (C a) ∧ κ = 0) ∨
      ∃ D : AdmissibleModel σ C τ P, ∀ b : C(P × ℝ, P × ℝ), IsCompact (b ⁻¹' {0}) →
        ∃ c : ℤ, ∀ (ψ ψ' : C(X, sphere (0 : W) 1)) (hψ : IsAdmissibleSphereMap σ C ψ)
          (hψ' : IsAdmissibleSphereMap σ C ψ'), StandardHomotopy D b ψ ψ' →
            ∀ i, d i ψ hψ - d i ψ' hψ' = c * κ i)
    {φ ψ : C(X, sphere (0 : W) 1)} (hψ : IsAdmissibleSphereMap σ C ψ) {N : Set X}
    (hN : IsClosed N) (hNi : ∀ g : Γ, ∀ x ∈ N, g • x ∈ N) (h : AdmissibleRelated σ C N φ ψ) {R : ℝ}
    (hR : 0 < R) (hNR : ∀ t : S, ‖t‖ ≤ 3 * R → τ.e t ∈ N → t ∈ P) :
    ∃ (ψ' : C(X, sphere (0 : W) 1)) (hψ' : IsAdmissibleSphereMap σ C ψ'),
      AdmissibleRelated σ C (N ∪ {x | ∃ (g : Γ) (u : P), ‖u‖ ≤ R ∧ x = g • τ.e u}) φ ψ' ∧
      ∃ c : ℤ, ∀ i, d i ψ hψ - d i ψ' hψ' = c * κ i := by
  obtain ⟨F, hF, h0, h1, hFN⟩ := h
  have h0' (x) : F (x, 0) ≠ 0 := by rw [h0]; exact ne_zero_of_mem_unit_sphere _
  have h1' (x) : F (x, 1) ≠ 0 := by rw [h1]; exact ne_zero_of_mem_unit_sphere _
  have hNR' (t : S) (ht : ‖t‖ ≤ 2 * R) : τ.e t ∈ N → t ∈ P := hNR t (by linarith)
  have hball {F' : C(X × I, W)} (hF' : IsAdmissible σ C F')
      (hN' : ∀ x ∈ N, ∀ s, F' (x, s) ≠ 0) (hu : ∀ u : P, ‖u‖ ≤ R → ∀ s, F' (τ.e u, s) ≠ 0)
      (x) (hx : x ∈ N ∪ {x | ∃ (g : Γ) (u : P), ‖u‖ ≤ R ∧ x = g • τ.e u}) (s) :
      F' (x, s) ≠ 0 := by
    rcases hx with hx | ⟨g, u, hu', rfl⟩
    · exact hN' x hx s
    · rw [hF'.smul, ne_eq, map_eq_zero_iff _ (σ g).injective]
      exact hu u hu' s
  rcases hκ with ⟨hd, rfl⟩ | ⟨D, hD⟩
  · obtain ⟨F', hF', h0'', h1'', hN', hu⟩ := exists_ne_zero_on hτ hP hF h0' h1' hN hNi hFN hR hNR'
      (isCompact_closedBall (0 : P) R) (fun u hu => by simpa using hu)
      (hasCoveringDimLE_closedBall_prod R) hd
    refine ⟨ψ, hψ, ⟨F', hF', fun x => (h0'' x).trans (h0 x), fun x => (h1'' x).trans (h1 x),
      hball hF' (fun x hx s => by rw [hN' x hx]; exact hFN x hx s) fun u hu' =>
        hu u (by simpa using hu')⟩, 0, fun i => by simp⟩
  · have hd : finrank ℝ P < finrank ℝ (C a) := by
      rw [← D.A.toLinearEquiv.finrank_eq, Module.finrank_prod, finrank_self]
      exact Nat.lt_succ_self _
    obtain ⟨F', hF', h0'', h1'', hN', hu⟩ := exists_ne_zero_on hτ hP hF h0' h1' hN hNi hFN hR hNR'
      (isCompact_sphere (0 : P) R) (fun u hu => (mem_sphere_zero_iff_norm.mp hu).le)
      (hasCoveringDimLE_sphere_prod hR) hd
    obtain ⟨ψ', hψ', F'', hF'', h0₂, h1₂, hN₂, hu₂, b, hb, hst⟩ := exists_change_over_ball hτ hP D
      F' hF' (fun x => (h0'' x).trans (h0 x)) (fun x => (h1'' x).trans (h1 x)) hN hNi
      (fun x hx s => by rw [hN' x hx]; exact hFN x hx s) hR hNR
      fun u hu' => hu u (mem_sphere_zero_iff_norm.mpr hu')
    obtain ⟨c, hc⟩ := hD b hb
    exact ⟨ψ', hψ', ⟨F'', hF'', h0₂, h1₂, hball hF'' hN₂ hu₂⟩, c, hc ψ ψ' hψ hψ' hst⟩

/-- **The differences of the invariants as sums over orbits.** Let `d i` be invariants of the
admissible maps to the unit sphere of `W` which do not change under admissible homotopies without
zeros, and let `ν` be a bounded invariant function on `X` for which the sets `{x | j ≤ ν x}` are
closed. Let `φ` and `ψ` be admissible maps which are related on a closed invariant set `N`, and let
there be local data with the numbers `κ a i` at all points `a` outside `N`. There are finitely many
points `a` outside `N` and integers `c a` such that for all `i` the difference of the invariants of
`ψ` and `φ` is the sum of the products `c a · κ a i`. The local data are given at some point `g a`
of the orbit of `a`. -/
theorem exists_sub_eq_sum_orbits
    (hd : ∀ i (φ ψ : C(X, sphere (0 : W) 1)) (hφ : IsAdmissibleSphereMap σ C φ)
      (hψ : IsAdmissibleSphereMap σ C ψ), AdmissibleRelated σ C univ φ ψ → d i ψ hψ = d i φ hφ)
    (hν : ∀ j, IsClosed {x | j ≤ ν x}) (hνg : ∀ (g : Γ) x, ν (g • x) = ν x) {m : ℕ}
    (hνm : ∀ x, ν x ≤ m) {φ ψ : C(X, sphere (0 : W) 1)} (hφ : IsAdmissibleSphereMap σ C φ)
    (hψ : IsAdmissibleSphereMap σ C ψ) {N : Set X} (hN : IsClosed N)
    (hNi : ∀ g : Γ, ∀ x ∈ N, g • x ∈ N)
    (h : AdmissibleRelated σ C N φ ψ) (κ : X → ι → ℤ)
    (hκ : ∀ a ∉ N, ∃ g : Γ, HasLocalChange σ C ν d (g • a) (κ a)) :
    ∃ c : X →₀ ℤ, (∀ a ∈ N, c a = 0) ∧ ∀ i,
      d i ψ hψ - d i φ hφ = c.sum fun a n => n * κ a i := by
  classical
  let A (j : ℕ) : Set X := N ∪ {x : X | j ≤ ν x}
  have hA (j) : IsClosed (A j) := hN.union (hν j)
  have hAi (j) (g : Γ) (x) (hx : x ∈ A j) : g • x ∈ A j :=
    hx.imp (hNi g x) fun h => by
      change j ≤ ν (g • x)
      rwa [hνg]
  let P (N' : Set X) : Prop := ∃ (ψ' : C(X, sphere (0 : W) 1)) (hψ' : IsAdmissibleSphereMap σ C ψ'),
    AdmissibleRelated σ C N' φ ψ' ∧ ∃ c : X →₀ ℤ, (∀ a ∈ N, c a = 0) ∧
      ∀ i,
        d i ψ hψ - d i ψ' hψ' = c.sum fun a n => n * κ a i
  have hPmono {N₁ N₂ : Set X} (h : N₁ ⊆ N₂) (h₂ : P N₂) : P N₁ := by
    obtain ⟨ψ', hψ', ⟨F, hF, h0, h1, hFN⟩, hc⟩ := h₂
    exact ⟨ψ', hψ', ⟨F, hF, h0, h1, fun x hx => hFN x (h hx)⟩, hc⟩
  -- the step from the points with `j < ν x` to those with `j ≤ ν x`
  have step (j : ℕ) (hj : P (A (j + 1))) : P (A j) := by
    obtain ⟨ψ₁, hψ₁, ⟨F, hF, h0, h1, hFA⟩, c₁, hc₁N, hc₁⟩ := hj
    let L : Set X := {x : X | j ≤ ν x}
    have hL : IsClosed L := hν j
    have hLi (g : Γ) (x) (hx : x ∈ L) : g • x ∈ L := by
      change j ≤ ν (g • x)
      rwa [hνg]
    -- a closed invariant neighbourhood without zeros
    let U : Set X := {x | ∀ s, F (x, s) ≠ 0}
    have hU : IsOpen U := by
      have : U = (Prod.fst '' (F ⁻¹' {0}))ᶜ := by
        ext x
        constructor
        · rintro hx ⟨⟨y, s⟩, hy, rfl⟩
          exact hx s hy
        · exact fun hx s hs => hx ⟨(x, s), hs, rfl⟩
      rw [this]
      exact ((isClosed_singleton.preimage F.continuous).isCompact.image
        continuous_fst).isClosed.isOpen_compl
    obtain ⟨Q, hW, hAW, hWU, hWi⟩ := EquivHopf.exists_invariant_closed_nhds (hA (j + 1)) hU
      (fun x hx => hFA x hx) fun g x hx s => by
        rw [hF.smul, ne_eq, map_eq_zero_iff _ (σ g).injective]
        exact hx s
    let Q₀ : Set X := L \ interior Q
    have hC : IsCompact Q₀ := (hL.sdiff isOpen_interior).isCompact
    -- the change near one orbit
    have hloc (a : X) (ha : a ∈ Q₀) : ∃ O B : Set X, O ∈ 𝓝 a ∧ IsClosed B ∧
        (∀ g : Γ, ∀ x ∈ B, g • x ∈ B) ∧ B ⊆ L ∧ L ∩ O ⊆ B ∧
        ∀ N' : Set X, IsClosed N' → (∀ g : Γ, ∀ x ∈ N', g • x ∈ N') → N' ⊆ A (j + 1) ∪ L →
          ∀ (ψ₂ : C(X, sphere (0 : W) 1)) (hψ₂ : IsAdmissibleSphereMap σ C ψ₂),
          AdmissibleRelated σ C N' φ ψ₂ →
          ∃ (ψ' : C(X, sphere (0 : W) 1)) (hψ' : IsAdmissibleSphereMap σ C ψ'),
            AdmissibleRelated σ C (N' ∪ B) φ ψ' ∧ ∃ c : ℤ, ∀ i,
              d i ψ₂ hψ₂ - d i ψ' hψ' = c * κ a i := by
      have haA : a ∉ A (j + 1) := fun h => ha.2 (hAW h)
      have hcard' : ν a = j :=
        le_antisymm (Nat.le_of_lt_succ (not_le.mp fun h => haA (Or.inr h))) ha.1
      obtain ⟨g₀, S, _, _, _, τ, P, hτ, hP, hνP, hτκ⟩ := hκ a fun h => haA (Or.inl h)
      have hO : τ.e ⁻¹' (A (j + 1))ᶜ ∈ 𝓝 (0 : S) :=
        ((hA _).isOpen_compl.preimage τ.e.continuous).mem_nhds (by
          rw [mem_preimage, τ.apply_zero]
          exact fun h => haA (by simpa using hAi (j + 1) g₀⁻¹ _ h))
      have hcard : ν (g₀ • a) = j := (hνg g₀ a).trans hcard'
      obtain ⟨R₀, hR₀, hR₀O⟩ := Metric.mem_nhds_iff.mp hO
      let R := R₀ / 4
      have hR : 0 < R := by positivity
      have hRA (t : S) (ht : ‖t‖ ≤ 3 * R) : τ.e t ∉ A (j + 1) :=
        hR₀O (mem_ball_zero_iff.mpr (by linarith [show 4 * R = R₀ by simp [R]; ring]))
      -- points of the tube on the stratum of the centre
      have hfix (t : S) (ht : τ.e t ∈ L) : t ∈ P := (hνP t).mp (hcard.trans_le ht)
      refine ⟨(fun x => g₀ • x) ⁻¹' (τ.e '' ball 0 R),
        {x | ∃ (g : Γ) (u : P), ‖u‖ ≤ R ∧ x = g • τ.e u}, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · have h := τ.isOpenEmbedding.image_mem_nhds.mpr (ball_mem_nhds (0 : S) hR)
        rw [τ.apply_zero] at h
        exact (continuous_const_smul g₀).continuousAt.preimage_mem_nhds h
      · have : {x | ∃ (g : Γ) (u : P), ‖u‖ ≤ R ∧ x = g • τ.e u} =
            ⋃ g : Γ, (fun u : P => g • τ.e u) '' closedBall 0 R := by
          ext x
          simp only [mem_ofPred_eq, mem_iUnion, mem_image, mem_closedBall_zero_iff, eq_comm]
        rw [this]
        refine isClosed_iUnion_of_finite fun g => ((isCompact_closedBall _ _).image ?_).isClosed
        exact (continuous_const_smul g).comp (by fun_prop)
      · rintro g x ⟨g', u, hu, rfl⟩
        exact ⟨g * g', u, hu, (mul_smul _ _ _).symm⟩
      · rintro x ⟨g, u, -, rfl⟩
        exact hLi g _ (hcard.symm.trans_le ((hνP u).mpr u.2))
      · rintro x ⟨hx, t, ht, hxt⟩
        have hx' : τ.e t ∈ L := by rw [hxt]; exact hLi g₀ x hx
        exact ⟨g₀⁻¹, ⟨t, hfix t hx'⟩, (mem_ball_zero_iff.mp ht).le, by simp [hxt]⟩
      · intro N' hN' hN'i hN'A ψ₂ hψ₂ h₂
        exact exists_related_union hτ hP hτκ hψ₂ hN' hN'i h₂ hR fun t ht htN =>
          hfix t ((hN'A htN).resolve_left (hRA t ht))
    choose! O B hO hB hBi hBL hOB hchange using hloc
    obtain ⟨t, ht, htC⟩ := hC.elim_nhds_subcover O hO
    let N₁ : Set X := A (j + 1) ∪ (Q ∩ L)
    have hsum (t : Finset X) (ht : ∀ a ∈ t, a ∈ Q₀) : P (N₁ ∪ ⋃ a ∈ t, B a) := by
      induction t using Finset.induction_on with
      | empty =>
        refine ⟨ψ₁, hψ₁, ⟨F, hF, h0, h1, fun x hx => ?_⟩, c₁, hc₁N, hc₁⟩
        simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty] at hx
        exact hx.elim (hFA x) fun h => hWU h.1
      | insert a t hat ih =>
        obtain ⟨ψ₂, hψ₂, h₂, c₂, hc₂N, hc₂⟩ := ih fun b hb => ht b (Finset.mem_insert_of_mem hb)
        have ha := ht a (Finset.mem_insert_self a t)
        have ht' (b) (hb : b ∈ t) : b ∈ Q₀ := ht b (Finset.mem_insert_of_mem hb)
        have hinv (g : Γ) (x) (hx : x ∈ N₁ ∪ ⋃ b ∈ t, B b) : g • x ∈ N₁ ∪ ⋃ b ∈ t, B b := by
          rcases hx with (hx | hx) | hx
          · exact Or.inl (Or.inl (hAi _ g x hx))
          · exact Or.inl (Or.inr ⟨hWi g x hx.1, hLi g x hx.2⟩)
          · obtain ⟨b, hb, hx⟩ := mem_iUnion₂.mp hx
            exact Or.inr (mem_iUnion₂.mpr ⟨b, hb, hBi b (ht' b hb) g x hx⟩)
        have hsub : N₁ ∪ ⋃ b ∈ t, B b ⊆ A (j + 1) ∪ L := by
          intro x hx
          rcases hx with (hx | hx) | hx
          · exact Or.inl hx
          · exact Or.inr hx.2
          · obtain ⟨b, hb, hx⟩ := mem_iUnion₂.mp hx
            exact Or.inr (hBL b (ht' b hb) hx)
        obtain ⟨ψ₃, hψ₃, h₃, n, hn⟩ := hchange a ha (N₁ ∪ ⋃ b ∈ t, B b)
          (((hA _).union (hW.inter hL)).union (t.finite_toSet.isClosed_biUnion fun b hb =>
            hB b (ht' b hb))) hinv hsub ψ₂ hψ₂ h₂
        refine ⟨ψ₃, hψ₃, ?_, c₂ + Finsupp.single a n, fun b hb => ?_, fun i => ?_⟩
        · rwa [Finset.set_biUnion_insert, union_comm (B a), ← union_assoc]
        · have hba : a ≠ b := by
            rintro rfl
            exact ha.2 (hAW (Or.inl hb))
          rw [Finsupp.add_apply, hc₂N b hb, Finsupp.single_eq_of_ne' hba, add_zero]
        · rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
            Finsupp.sum_single_index (zero_mul _), ← hc₂, ← hn]
          ring
    refine hPmono (fun x hx => ?_) (hsum t ht)
    rcases hx with hx | hx
    · exact Or.inl (Or.inl (Or.inl hx))
    · by_cases hxW : x ∈ interior Q
      · exact Or.inl (Or.inr ⟨interior_subset hxW, hx⟩)
      · obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp (htC ⟨hx, hxW⟩)
        exact Or.inr (mem_iUnion₂.mpr ⟨b, hb, hOB b (ht b hb) ⟨hx, hxb⟩⟩)
  have hall : ∀ k : ℕ, P (A (m + 1 - k)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨ψ, hψ, ?_, 0, fun _ _ => rfl, fun i => by simp⟩
      have : A (m + 1) = N := by
        refine union_eq_left.mpr fun x hx => ?_
        exact absurd (hx.trans (hνm x)) (by omega)
      rw [Nat.sub_zero, this]
      exact h
    | succ k ih =>
      by_cases hk : k < m + 1
      · refine step _ ?_
        rwa [show m + 1 - (k + 1) + 1 = m + 1 - k by omega]
      · rwa [show m + 1 - (k + 1) = m + 1 - k by omega]
  obtain ⟨ψ', hψ', ⟨F, hF, h0, h1, hFN⟩, c, hcN, hc⟩ := hall (m + 1)
  refine ⟨c, hcN, fun i => ?_⟩
  rw [← hc i, hd i φ ψ' hφ hψ' ⟨F, hF, h0, h1, fun x _ s => hFN x (Or.inr (by simp)) s⟩]

end TopComb.OrbitDegreeMaximalRank
