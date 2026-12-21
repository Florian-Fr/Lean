module

public import TopComb.HW.FKTLemma5Frontier

@[expose] public section

/-!
# Step B of Weber's theorem: b) and c) of Lemma 5 for the collar ball (W4)

Weber's ball `J` of Lemma 5 ([We67, §6]) is taken to be the collar ball
`J = E ∪ κ ((Δ * B) × [0, η])`, and b) is stated for the image `V` of Weber's slice of `τ` in
place of `f(face τ)`. Then b) and c) of Lemma 5 ask that `J` meets `V` (b)) and `f(face σ)`
(c)) in proper balls. This file proves it for any
compact PL manifold `V` in which the collar of `∂N` restricts to a collar of `∂N ∩ V`:

* `TubeFrame.isProperBallPair_joinSet_base_link`: a proper pair `(B, A)` of the link sphere
  gives the proper pair `(Δ * B, A)` (b): `(Δ * B) ∩ V = B ∩ f(Λ_τ)`).
* `TubeFrame.isProperBallPair_joinSet_base_join`: it also gives the proper pair
  `(Δ * B, Δ * A)` (c): `(Δ * B) ∩ f(face σ) = Δ * (B ∩ f(Λ_σ))`).
* `TubeFrame.notMem_closure_compl_joinSet`: the points of the interior of `B` are interior points
  of `Δ * B` in `∂N`.
* `eventually_unionCollar_properPair`: **b), c) of Lemma 5**: for all small `ε` and all
  `0 < η < 1/2`, `(J, J ∩ V)` is a proper ball pair, when `C₄ ∩ V` and `C₄ ∩ ∂N ∩ V` are
  collapsible, the zero points of the neighbourhood function in `V` and in `∂N ∩ V` are interior
  points, and `(Δ * B, (Δ * B) ∩ V)` is a proper pair, in codimension `≥ 3`
  (`eventually_weberE_properPair`, `eventually_sublevel_properPair` in the sphere `∂N`,
  `isProperBallPair_union_collar`).

## References

* [We67] C. Weber, *Plongements de polyèdres dans le domaine métastable*, Comment. Math. Helv. 42
  (1967) 1–27, §6.
-/

noncomputable section

open Set Filter Topology Metric
open scoped Finset

namespace TopComb.HW

variable {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → Fin d → ℝ}

namespace TubeFrame

/-- **`(Δ * B, A)` is proper for a proper pair `(B, A)` of the link sphere** (`A` is the part of
`V` in `Δ * B` when `V ∩ ∂N` lies in the link sphere, as for Weber's slice of `τ`). -/
theorem isProperBallPair_joinSet_base_link {m₀ : ℕ} (Φ : TubeFrame a m₀) (hm₀ : 0 < m₀)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) {k : ℕ} {B A : Set (Fin d → ℝ)}
    (hBA : IsProperBallPair (m₀ - 1) k B A) (hBS : B ⊆ Φ.link δ) :
    IsProperBallPair (d - 1) k (joinSet (Φ.base lam) B) A := by
  obtain ⟨⟨hB, hA, hAB⟩, hbd⟩ := hBA
  obtain ⟨hD, hDbd⟩ := Φ.joinSet_base_ball hm₀ hlam hδ hB hBS
  refine ⟨⟨hD, hA, fun y hy => Or.inl (Or.inr (hAB hy))⟩, ?_⟩
  rw [hDbd, ← hbd]
  apply Set.Subset.antisymm
  · rintro y ⟨hyA, hy⟩
    exact ⟨hyA, Φ.link_inter_joinSet_base hδ
      (fun z hz => hBS (plBoundary_subset _ _ hz)) ⟨hBS (hAB hyA), hy⟩⟩
  · rintro y ⟨hyA, hy⟩
    exact ⟨hyA, Or.inl (Or.inr hy)⟩

/-- **`(Δ * B, Δ * A)` is proper for a proper pair `(B, A)` of the link sphere** (`Δ * A` is the
part of `f(face σ)` in `Δ * B`). -/
theorem isProperBallPair_joinSet_base_join {m₀ : ℕ} (Φ : TubeFrame a m₀) (hm₀ : 0 < m₀)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) {k : ℕ} {B A : Set (Fin d → ℝ)}
    (hBA : IsProperBallPair (m₀ - 1) k B A) (hBS : B ⊆ Φ.link δ) :
    IsProperBallPair (d - 1) (Fintype.card ι - 1 + k) (joinSet (Φ.base lam) B)
      (joinSet (Φ.base lam) A) := by
  have hcard := Φ.card_eq
  have hpos := Fintype.card_pos (α := ι)
  rcases (by omega : Fintype.card ι = 1 ∨ 2 ≤ Fintype.card ι) with h1 | h2
  · have hΔ := Φ.base_eq_empty h1 lam
    have hd : d - 1 = m₀ - 1 := by omega
    rw [hΔ, joinSet_empty_left, joinSet_empty_left, hd, h1]
    simpa using hBA
  · obtain ⟨k', hk⟩ : ∃ k', Fintype.card ι = k' + 2 := ⟨Fintype.card ι - 2, by omega⟩
    have hΔs := Φ.isPLSphere_base hk hlam
    have h := IsProperBallPair.joinSet_sphere hΔs hBA (Φ.isJoinInj_base (lam := lam) hδ hBS)
    have hd : d - 1 = k' + (m₀ - 1) + 1 := by omega
    have hk' : Fintype.card ι - 1 + k = k' + k + 1 := by omega
    rw [hd, hk']
    exact h

/-- **The interior points of `B` are interior points of `Δ * B` in `∂N`**: a point of
`B ∖ ∂B` is not in the closure of `∂N ∖ Δ * B`. -/
theorem notMem_closure_compl_joinSet {m₀ : ℕ} (Φ : TubeFrame a m₀) (hm₀ : 0 < m₀)
    (hd2 : 2 ≤ d) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) {B : Set (Fin d → ℝ)}
    (hB : IsPLBallE (m₀ - 1) B) (hBS : B ⊆ Φ.link δ) {x : Fin d → ℝ}
    (hx : x ∈ B \ plBoundary (m₀ - 1) B) :
    x ∉ closure ({z | Φ.gauge lam δ z = 1} \ joinSet (Φ.base lam) B) := by
  obtain ⟨n, rfl⟩ : ∃ n, m₀ = n + 1 := ⟨m₀ - 1, by omega⟩
  obtain ⟨r', hr'⟩ : ∃ r', Fintype.card ι = r' + 1 :=
    ⟨Fintype.card ι - 1, by have := Fintype.card_pos (α := ι); omega⟩
  have hcard := Φ.card_eq
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hrn : r' + n = m + 1 := by omega
  obtain ⟨hDb, hDbd⟩ := Φ.joinSet_base_ball (Nat.succ_pos n) hlam hδ hB hBS
  have hDball : IsPLBallE (m + 1) (joinSet (Φ.base lam) B) := by simpa using hDb
  have hDbd' : plBoundary (m + 1) (joinSet (Φ.base lam) B) =
      joinSet (Φ.base lam) (plBoundary (n + 1 - 1) B) := by simpa using hDbd
  have hDL : joinSet (Φ.base lam) B ⊆ {z | Φ.gauge lam δ z = 1} := fun y hy =>
    (Φ.gauge_eq_one_iff hlam hδ y).2 (joinSet_mono_right hBS hy)
  have hM : IsPLManifold (m + 1) {z | Φ.gauge lam δ z = 1} := by
    have := Φ.isPLSphere_level hr' hlam hδ
    rw [hrn] at this
    exact this.isPLManifold
  intro hcl
  have hxD : x ∈ joinSet (Φ.base lam) B := Or.inl (Or.inr hx.1)
  have hxbd : x ∉ plBoundary (m + 1) (joinSet (Φ.base lam) B) := by
    rw [hDbd']
    intro h
    exact hx.2 (Φ.link_inter_joinSet_base hδ
      (fun z hz => hBS (plBoundary_subset _ _ hz)) ⟨hBS hx.1, h⟩)
  have hnb := UKCollar.mem_nhdsWithin_of_not_mem_plBoundary hM hDball hDL hxD hxbd
  obtain ⟨u, hu, hxu, huD⟩ := mem_nhdsWithin.1 hnb
  obtain ⟨z, hzu, hzL, hzD⟩ := mem_closure_iff.1 hcl u hu hxu
  exact hzD (huD ⟨hzu, hzL⟩)

/-- `(Δ * B) ∩ V = B ∩ A'` when `V` meets `∂N` in a part `A'` of the link sphere (b): `V` the image
of Weber's slice, `A' = f(Λ_τ)`). -/
theorem joinSet_base_inter_of_link {m₀ : ℕ} (Φ : TubeFrame a m₀) {lam δ : ℝ} (hlam : 0 < lam)
    (hδ : 0 < δ) {B V A' : Set (Fin d → ℝ)} (hBS : B ⊆ Φ.link δ)
    (hVL : {z | Φ.gauge lam δ z = 1} ∩ V = A') (hA'S : A' ⊆ Φ.link δ) :
    joinSet (Φ.base lam) B ∩ V = B ∩ A' := by
  apply Set.Subset.antisymm
  · rintro y ⟨hyD, hyV⟩
    have hyA' : y ∈ A' :=
      hVL ▸ ⟨(Φ.gauge_eq_one_iff hlam hδ y).2 (joinSet_mono_right hBS hyD), hyV⟩
    exact ⟨Φ.link_inter_joinSet_base hδ hBS ⟨hA'S hyA', hyD⟩, hyA'⟩
  · rintro y ⟨hyB, hyA'⟩
    exact ⟨Or.inl (Or.inr hyB), (hVL ▸ hyA' : y ∈ _ ∩ V).2⟩

/-- `(Δ * B) ∩ V = Δ * (B ∩ A')` when `V` meets `∂N` in `Δ * A'`, `A'` in the link sphere
(c): `V = f(face σ)`, `A' = f(Λ_σ)`). -/
theorem joinSet_base_inter_of_join {m₀ : ℕ} (Φ : TubeFrame a m₀) {lam δ : ℝ} (hlam : 0 < lam)
    (hδ : 0 < δ) {B V A' : Set (Fin d → ℝ)} (hBS : B ⊆ Φ.link δ)
    (hVL : V ∩ {z | Φ.gauge lam δ z = 1} = joinSet (Φ.base lam) A') (hA'S : A' ⊆ Φ.link δ) :
    joinSet (Φ.base lam) B ∩ V = joinSet (Φ.base lam) (B ∩ A') := by
  apply Set.Subset.antisymm
  · rintro y ⟨hyD, hyV⟩
    have hyL : y ∈ V ∩ {z | Φ.gauge lam δ z = 1} :=
      ⟨hyV, (Φ.gauge_eq_one_iff hlam hδ y).2 (joinSet_mono_right hBS hyD)⟩
    rw [hVL] at hyL
    exact Φ.inter_joinSet_base hδ hBS hA'S ⟨hyD, hyL⟩
  · intro y hy
    have hyA' : y ∈ joinSet (Φ.base lam) A' := joinSet_mono_right inter_subset_right hy
    rw [← hVL] at hyA'
    exact ⟨joinSet_mono_right inter_subset_left hy, hyA'.1⟩

end TubeFrame

/-- **b), c) of Weber's Lemma 5 for the collar ball** ([We67, §6]). In the situation of
`eventually_weberLemma5Props` (a two-sided collar `κ` of
`∂N = {G = 1}` in the cube `closedBall 0 R`, Weber's `C₄` with collapsible `C₄ ∩ ∂N`, the
neighbourhood function `ψ` of `exists_weberE` with its zero points below `∂N` in the interior of
the cube, and the balls `E = weberE G R ψ ε`), let `D ⊆ ∂N` be a PL `(d-1)`-ball with the points
of `C₄ ∩ ∂N` interior to `D` in `∂N`, and let `V` be a compact PL `(k+1)`-manifold in the cube in
which the collar restricts to a collar of `∂N ∩ V`, a PL `k`-manifold, such that `C₄ ∩ V` and
`C₄ ∩ ∂N ∩ V` are collapsible, the zero points of `ψ` in `V` and those of `C₄ ∩ ∂N ∩ V` are
interior points of `V` and of `∂N ∩ V`, and `(D, D ∩ V)` is a proper pair, with `k + 4 ≤ d`.
Then for all small `ε` and all `0 < η < 1/2`, `(J, J ∩ V)` is a proper `(d, k + 1)` ball pair,
`J = E ∪ κ (D × [0, η])`. -/
theorem eventually_unionCollar_properPair {m₀ : ℕ} (Φ : TubeFrame a m₀) (hm₀ : 0 < m₀)
    {lam δ R : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (hR0 : 0 < R)
    {κ : (Fin d → ℝ) × ℝ → Fin d → ℝ} {ρ' : (Fin d → ℝ) → (Fin d → ℝ) × ℝ}
    {g : (Fin d → ℝ) → ℝ}
    (hc : RelRegNbhd.IsTwoSidedCollar (closedBall 0 R) {z | Φ.gauge lam δ z = 1} κ ρ' g)
    (hg0 : ∀ x ∈ closedBall (0 : Fin d → ℝ) R, (0 ≤ g x ↔ 1 ≤ Φ.gauge lam δ x))
    {C : Set (Fin d → ℝ)} (hcol : ∃ z, Collapses C {z}) (hCQ : C ⊆ closedBall 0 R)
    (hCG : ∀ x ∈ C, 1 ≤ Φ.gauge lam δ x)
    (hcolA : ∃ z, Collapses (C ∩ {z | Φ.gauge lam δ z = 1}) {z})
    {ψ : (Fin d → ℝ) → ℝ} (hψpl : TauCeti.IsPiecewiseAffineOn ψ (closedBall 0 R))
    (hψ0 : ∀ x ∈ closedBall (0 : Fin d → ℝ) R, 0 ≤ ψ x)
    (hψZ : ∀ x ∈ closedBall (0 : Fin d → ℝ) R, 1 ≤ Φ.gauge lam δ x → (ψ x = 0 ↔ x ∈ C))
    (hψκ : ∀ y ∈ {z | Φ.gauge lam δ z = 1}, ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ψ (κ (y, t)) = ψ y)
    (hlow : ∀ x ∈ closedBall (0 : Fin d → ℝ) R, ψ x = 0 → -1 / 2 ≤ g x →
      x ∈ C ∪ κ '' ((C ∩ {z | Φ.gauge lam δ z = 1}) ×ˢ Icc (-1 / 2 : ℝ) 0))
    (hint : C ∪ κ '' ((C ∩ {z | Φ.gauge lam δ z = 1}) ×ˢ Icc (-1 / 2 : ℝ) 0) ⊆
      interior (closedBall 0 R))
    (hE : ∀ U : Set (Fin d → ℝ), IsOpen U → C ⊆ U → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsPLBallE d (weberE (Φ.gauge lam δ) R ψ ε) ∧
      weberE (Φ.gauge lam δ) R ψ ε ⊆ U ∧ C ⊆ weberE (Φ.gauge lam δ) R ψ ε ∧
      C ∩ plBoundary d (weberE (Φ.gauge lam δ) R ψ ε) ⊆ {z | Φ.gauge lam δ z = 1} ∧
      ∀ y ∈ {z | Φ.gauge lam δ z = 1}, ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        (κ (y, t) ∈ weberE (Φ.gauge lam δ) R ψ ε ↔ y ∈ weberE (Φ.gauge lam δ) R ψ ε))
    {D : Set (Fin d → ℝ)} (hD : IsPLBallE (d - 1) D) (hDL : D ⊆ {z | Φ.gauge lam δ z = 1})
    (hCD : ∀ x ∈ C ∩ {z | Φ.gauge lam δ z = 1},
      x ∉ closure ({z | Φ.gauge lam δ z = 1} \ D))
    {k : ℕ} (hk : k + 4 ≤ d) {V : Set (Fin d → ℝ)} (hV : IsPLManifold (k + 1) V)
    (hVQ : V ⊆ closedBall 0 R)
    (hcV : RelRegNbhd.IsTwoSidedCollar V ({z | Φ.gauge lam δ z = 1} ∩ V) κ ρ' g)
    (hVL : IsPLManifold k ({z | Φ.gauge lam δ z = 1} ∩ V))
    (hcolV : ∃ z, Collapses (C ∩ V) {z})
    (hintV : ∀ x ∈ V, x ∈ C ∪ κ '' ((C ∩ {z | Φ.gauge lam δ z = 1}) ×ˢ Icc (-1 / 2 : ℝ) 0) →
      IsPLInteriorPoint (k + 1) V x)
    (hcolLV : ∃ z, Collapses (C ∩ {z | Φ.gauge lam δ z = 1} ∩ V) {z})
    (hintLV : ∀ x ∈ C ∩ {z | Φ.gauge lam δ z = 1} ∩ V,
      IsPLInteriorPoint k ({z | Φ.gauge lam δ z = 1} ∩ V) x)
    (hDV : IsProperBallPair (d - 1) k D (D ∩ V)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ η : ℝ, 0 < η → η < 1 / 2 →
      IsProperBallPair d (k + 1) (weberE (Φ.gauge lam δ) R ψ ε ∪ κ '' (D ×ˢ Icc 0 η))
        ((weberE (Φ.gauge lam δ) R ψ ε ∪ κ '' (D ×ˢ Icc 0 η)) ∩ V) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, m₀ = n + 1 := ⟨m₀ - 1, by omega⟩
  obtain ⟨r', hr'⟩ : ∃ r', Fintype.card ι = r' + 1 :=
    ⟨Fintype.card ι - 1, by have := Fintype.card_pos (α := ι); omega⟩
  have hcard := Φ.card_eq
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hrn : r' + n = m + 1 := by omega
  set G := Φ.gauge lam δ with hGdef
  set L := {z | G z = 1} with hLdef
  have hS : IsPLSphere (m + 1) L := by
    have := Φ.isPLSphere_level hr' hlam hδ
    rw [hrn] at this
    exact this
  have hM := hS.isPLManifold
  have hLc : IsClosed L := hc.polyL.isCompact.isClosed
  have hD' : IsPLBallE (m + 1) D := by simpa using hD
  have hDV' : IsProperBallPair (m + 1) k D (D ∩ V) := by simpa using hDV
  have hCU : C ⊆ (closure (L \ D))ᶜ := fun x hxC hcl =>
    hCD x ⟨hxC, closure_minimal sdiff_subset hLc hcl⟩ hcl
  -- the pair `(E, E ∩ V)`
  have hEV := eventually_weberE_properPair Φ hR0 hc hg0 hcol hCQ hCG hψpl hψ0 hψZ hψκ hlow hint
    hV hVQ hcV hcolV hintV
  -- the bottom pair `(E ∩ ∂N, E ∩ ∂N ∩ V)`
  have hnf : IsNbhdFn L (C ∩ L) ψ :=
    ⟨(hψpl.mono hc.subset).isPLOn, fun y hy => hψ0 y (hc.subset hy), fun y hy => by
      rw [hψZ y (hc.subset hy) hy.ge]
      exact ⟨fun h => ⟨h, hy⟩, fun h => h.1⟩⟩
  have hCLV : C ∩ L ∩ (L ∩ V) = C ∩ L ∩ V := by
    ext x
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.2, h.2⟩⟩
  have hcolA' : ∃ x₀ ∈ C ∩ L, Collapses (C ∩ L) {x₀} := by
    obtain ⟨z, hz⟩ := hcolA; exact ⟨z, hz.subset (mem_singleton z), hz⟩
  have hcolLV' : ∃ x₀ ∈ C ∩ L ∩ (L ∩ V), Collapses (C ∩ L ∩ (L ∩ V)) {x₀} := by
    rw [hCLV]
    obtain ⟨z, hz⟩ := hcolLV; exact ⟨z, hz.subset (mem_singleton z), hz⟩
  have hbot := eventually_sublevel_properPair hM hVL inter_subset_left hnf hcolA'
    inter_subset_right (fun x hx => IsPLSphere.isPLInteriorPoint (by omega) hS hx.2) hcolLV'
    (fun x hx => hintLV x (hCLV ▸ hx))
  filter_upwards [hE _ isClosed_closure.isOpen_compl hCU, hEV, hbot] with ε hε1 hε2 hε3
  obtain ⟨hEb, hEU, -, -, hEprod⟩ := hε1
  intro η hη hη2
  set E := weberE G R ψ ε with hEdef
  have hEL : E ∩ L = {x | x ∈ L ∧ ψ x ≤ ε} := by
    ext y
    exact ⟨fun h => ⟨h.2, h.1.2.2⟩, fun h => ⟨⟨hc.subset h.1, h.1.ge, h.2⟩, h.1⟩⟩
  have hE'V : IsProperBallPair (m + 1) k (E ∩ L) (E ∩ L ∩ V) := by
    have h3 : {x | x ∈ L ∧ ψ x ≤ ε} ∩ (L ∩ V) = {x | x ∈ L ∧ ψ x ≤ ε} ∩ V := by
      ext y
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.1, h.2⟩⟩
    rw [hEL, ← h3]
    exact hε3
  have hED : E ∩ L ⊆ D := by
    rintro y ⟨hyE, hyL⟩
    by_contra hyD
    exact hEU hyE (subset_closure ⟨hyL, hyD⟩)
  have hEQ : E ⊆ closedBall 0 R := fun x hx => hx.1
  have hEg : ∀ x ∈ E, 0 ≤ g x := fun x hx => (hg0 x hx.1).2 hx.2.1
  -- `V` is a product along the half collar
  have hVprod : ∀ y ∈ L, ∀ t ∈ Icc (0 : ℝ) (1 / 2), (κ (y, t) ∈ V ↔ y ∈ V) := by
    intro y hy t ht
    have htI : (y, t) ∈ L ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨hy, by linarith [ht.1], by linarith [ht.2]⟩
    constructor
    · intro hκV
      have hg := hc.gκ _ htI
      obtain ⟨hm, -⟩ := hcV.κρ _ hκV (by rw [hg]; exact htI.2.1) (by rw [hg]; exact htI.2.2)
      rw [hc.ρκ _ htI] at hm
      exact hm.1.2
    · intro hyV
      exact hcV.mapsTo ⟨⟨hy, hyV⟩, htI.2⟩
  exact isProperBallPair_union_collar hc hEb hEQ hEg hEprod hE'V.1.1 hD' hDL hED hη hη2 hVprod
    hk hε2 hE'V hDV'

/-- The collar ball lies in `{G ≥ 1}`. -/
theorem unionCollar_subset_ge {R : ℝ} {G : (Fin d → ℝ) → ℝ} {κ : (Fin d → ℝ) × ℝ → Fin d → ℝ}
    {ρ' : (Fin d → ℝ) → (Fin d → ℝ) × ℝ} {g : (Fin d → ℝ) → ℝ}
    (hc : RelRegNbhd.IsTwoSidedCollar (closedBall 0 R) {z | G z = 1} κ ρ' g)
    (hg0 : ∀ x ∈ closedBall (0 : Fin d → ℝ) R, (0 ≤ g x ↔ 1 ≤ G x)) {ψ : (Fin d → ℝ) → ℝ}
    {ε η : ℝ} (hη1 : η ≤ 1) {D : Set (Fin d → ℝ)} (hDL : D ⊆ {z | G z = 1}) :
    weberE G R ψ ε ∪ κ '' (D ×ˢ Icc 0 η) ⊆ {y | 1 ≤ G y} := by
  rintro y (hyE | ⟨⟨z, t⟩, ⟨hzD, ht⟩, rfl⟩)
  · exact hyE.2.1
  · have hp : (z, t) ∈ {z | G z = 1} ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨hDL hzD, by linarith [ht.1], by linarith [ht.2]⟩
    have hg := hc.gκ _ hp
    exact (hg0 _ (hc.mapsTo hp)).1 (by rw [hg]; exact ht.1)

/-- **Weber's Lemma 5 for the collar ball** ([We67, §6]; b) for the image of Weber's
slice): a)–f) (`WeberLemma5Props`) and `WeberLemma5Extra` for
`J = E ∪ κ ((Δ * B) × [0, η])`, `J' = Δ * B` and `B`, for all small `ε` and all `0 < η < 1/2`.
The hypotheses are those of `eventually_weberLemma5Props` and of `eventually_unionCollar_properPair`
for `V = Vτ` (the image of Weber's slice of `τ`, with `Vτ ∩ ∂N = f(Λ_τ)` and
`Vτ ∩ {G ≥ 1} = f(τ₂)`) and for `V = f(face σ)` (with `f(face σ) ∩ ∂N = Δ * f(Λ_σ)`), in
codimension `≥ 3`. -/
theorem eventually_weberLemma5_collar {N m₀ : ℕ} (Φ : TubeFrame a m₀) (hm₀ : 0 < m₀)
    {lam δ θ R : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (hR0 : 0 < R)
    {κ : (Fin d → ℝ) × ℝ → Fin d → ℝ} {ρ' : (Fin d → ℝ) → (Fin d → ℝ) × ℝ}
    {g : (Fin d → ℝ) → ℝ}
    (hc : RelRegNbhd.IsTwoSidedCollar (closedBall 0 R) {z | Φ.gauge lam δ z = 1} κ ρ' g)
    (hg0 : ∀ x ∈ closedBall (0 : Fin d → ℝ) R, (0 ≤ g x ↔ 1 ≤ Φ.gauge lam δ x))
    (hg1 : ∀ x ∈ closedBall (0 : Fin d → ℝ) R, (g x ≤ 1 ↔ Φ.gauge lam δ x ≤ (1 - θ)⁻¹))
    (K : Cx N) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (b : Fin (N + 1) → ℝ)
    (σ τ : Finset (Fin (N + 1))) (hστ : ¬ σ ⊆ τ) (hτσ : ¬ τ ⊆ σ)
    (hι : Fintype.card ι = #(σ ∩ τ)) (hkσ : #σ + 2 ≤ d) (hkτ : #τ - #(σ ∩ τ) + 3 ≤ d)
    {r : ℕ} (T : Fin r → Finset (Fin (N + 1))) {C A B : Set (Fin d → ℝ)}
    (hcol : ∃ z, Collapses C {z}) (hCQ : C ⊆ closedBall 0 R)
    (hCG : ∀ x ∈ C, 1 ≤ Φ.gauge lam δ x)
    (hcolA : ∃ z, Collapses A {z}) (hCA : C ∩ {z | Φ.gauge lam δ z = 1} = A)
    {ψ : (Fin d → ℝ) → ℝ} (hψpl : TauCeti.IsPiecewiseAffineOn ψ (closedBall 0 R))
    (hψ0 : ∀ x ∈ closedBall (0 : Fin d → ℝ) R, 0 ≤ ψ x)
    (hψZ : ∀ x ∈ closedBall (0 : Fin d → ℝ) R, 1 ≤ Φ.gauge lam δ x → (ψ x = 0 ↔ x ∈ C))
    (hψκ : ∀ y ∈ {z | Φ.gauge lam δ z = 1}, ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ψ (κ (y, t)) = ψ y)
    (hlow : ∀ x ∈ closedBall (0 : Fin d → ℝ) R, ψ x = 0 → -1 / 2 ≤ g x →
      x ∈ C ∪ κ '' (A ×ˢ Icc (-1 / 2 : ℝ) 0))
    (hint : C ∪ κ '' (A ×ˢ Icc (-1 / 2 : ℝ) 0) ⊆ interior (closedBall 0 R))
    (hE : ∀ U : Set (Fin d → ℝ), IsOpen U → C ⊆ U → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsPLBallE d (weberE (Φ.gauge lam δ) R ψ ε) ∧
      weberE (Φ.gauge lam δ) R ψ ε ⊆ U ∧ C ⊆ weberE (Φ.gauge lam δ) R ψ ε ∧
      C ∩ plBoundary d (weberE (Φ.gauge lam δ) R ψ ε) ⊆ {z | Φ.gauge lam δ z = 1} ∧
      ∀ y ∈ {z | Φ.gauge lam δ z = 1}, ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        (κ (y, t) ∈ weberE (Φ.gauge lam δ) R ψ ε ↔ y ∈ weberE (Φ.gauge lam δ) R ψ ε))
    (hB : IsPLBallE (m₀ - 1) B) (hBS : B ⊆ Φ.link δ) (hAB : A ⊆ B \ plBoundary (m₀ - 1) B)
    (hY : f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ} ∩ f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ} ⊆ A)
    (hBσ : IsProperBallPair (m₀ - 1) (#σ - #(σ ∩ τ) - 1) B
      (B ∩ f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ}))
    (hBτ : IsProperBallPair (m₀ - 1) (#τ - #(σ ∩ τ) - 1) B
      (B ∩ f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ}))
    (hX : f '' (face σ ∩ {x | 1 ≤ Φ.gauge lam δ (f x)}) ∩
      f '' outerSlice (face τ) b {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
        (fun x => Φ.gauge lam δ (f x)) ⊆ C)
    (hTc : ∀ j, IsClosed (f '' face (T j))) (hTC : ∀ j, Disjoint C (f '' face (T j)))
    (hTN : ∀ j, Disjoint (f '' face (T j))
      {z | z ∈ closedBall (0 : Fin d → ℝ) R ∧ Φ.gauge lam δ z ≤ (1 - θ)⁻¹})
    (hstar : ∀ T ∈ K.faces, ¬ σ ⊆ T → (∃ T' ∈ K.faces, σ ⊆ T' ∧ T ⊆ T') →
      IsClosed (f '' face T) ∧ Disjoint C (f '' face T) ∧
      ∀ y ∈ joinSet (Φ.base lam) B, ∀ t ∈ Icc (0 : ℝ) (1 / 2), κ (y, t) ∈ f '' face T →
        y ∈ Φ.base lam)
    (hz₀ : ∃ z ∈ Φ.link δ, z ∉ B)
    -- the image `Vτ` of Weber's slice of `τ`
    {Vτ : Set (Fin d → ℝ)} (hVτ : IsPLManifold (#τ - #(σ ∩ τ)) Vτ) (hVτQ : Vτ ⊆ closedBall 0 R)
    (hVτL : {z | Φ.gauge lam δ z = 1} ∩ Vτ = f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ})
    (hVτG : Vτ ∩ {z | 1 ≤ Φ.gauge lam δ z} =
      f '' outerSlice (face τ) b {x | x ∈ face τ ∧ f x ∈ Φ.link δ} (fun x => Φ.gauge lam δ (f x)))
    (hcVτ : RelRegNbhd.IsTwoSidedCollar Vτ ({z | Φ.gauge lam δ z = 1} ∩ Vτ) κ ρ' g)
    (hVτLm : IsPLManifold (#τ - #(σ ∩ τ) - 1) (f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ}))
    (hcolVτ : ∃ z, Collapses (C ∩ Vτ) {z})
    (hintVτ : ∀ x ∈ Vτ, x ∈ C ∪ κ '' (A ×ˢ Icc (-1 / 2 : ℝ) 0) →
      IsPLInteriorPoint (#τ - #(σ ∩ τ)) Vτ x)
    (hcolLVτ : ∃ z, Collapses (A ∩ Vτ) {z})
    (hintLVτ : ∀ x ∈ A ∩ Vτ, IsPLInteriorPoint (#τ - #(σ ∩ τ) - 1)
      (f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ}) x)
    -- `f(face σ)`
    (hVσ : IsPLManifold (#σ - 1) (f '' face σ)) (hVσQ : f '' face σ ⊆ closedBall 0 R)
    (hVσL : f '' face σ ∩ {z | Φ.gauge lam δ z = 1} =
      joinSet (Φ.base lam) (f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ}))
    (hcVσ : RelRegNbhd.IsTwoSidedCollar (f '' face σ)
      ({z | Φ.gauge lam δ z = 1} ∩ f '' face σ) κ ρ' g)
    (hVσLm : IsPLManifold (#σ - 2)
      (joinSet (Φ.base lam) (f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ})))
    (hcolVσ : ∃ z, Collapses (C ∩ f '' face σ) {z})
    (hintVσ : ∀ x ∈ f '' face σ, x ∈ C ∪ κ '' (A ×ˢ Icc (-1 / 2 : ℝ) 0) →
      IsPLInteriorPoint (#σ - 1) (f '' face σ) x)
    (hcolLVσ : ∃ z, Collapses (A ∩ f '' face σ) {z})
    (hintLVσ : ∀ x ∈ A ∩ f '' face σ, IsPLInteriorPoint (#σ - 2)
      (joinSet (Φ.base lam) (f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ})) x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ η : ℝ, 0 < η → η < 1 / 2 →
      WeberLemma5Props Φ lam δ f b σ τ T
        (weberE (Φ.gauge lam δ) R ψ ε ∪ κ '' (joinSet (Φ.base lam) B ×ˢ Icc 0 η))
        (joinSet (Φ.base lam) B) B ∧
      WeberLemma5Extra K f σ τ Φ lam δ b
        (weberE (Φ.gauge lam δ) R ψ ε ∪ κ '' (joinSet (Φ.base lam) B ×ˢ Icc 0 η))
        (joinSet (Φ.base lam) B) B := by
  classical
  have hcard := Φ.card_eq
  have hιpos := Fintype.card_pos (α := ι)
  have hd2 : 2 ≤ d := by omega
  have hσc : #(σ ∩ τ) < #σ := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
    ⟨Finset.inter_subset_left, fun h => hστ (by rw [← h]; exact Finset.inter_subset_right)⟩)
  have hτc : #(σ ∩ τ) < #τ := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
    ⟨Finset.inter_subset_right, fun h => hτσ (by rw [← h]; exact Finset.inter_subset_left)⟩)
  set G := Φ.gauge lam δ with hGdef
  set L := {z | G z = 1} with hLdef
  set D := joinSet (Φ.base lam) B with hDdef
  set Λσ := f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ} with hΛσ
  set Λτ := f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ} with hΛτ
  have hΛσS : Λσ ⊆ Φ.link δ := by rintro _ ⟨x, hx, rfl⟩; exact hx.2
  have hΛτS : Λτ ⊆ Φ.link δ := by rintro _ ⟨x, hx, rfl⟩; exact hx.2
  have hDb := Φ.joinSet_base_ball hm₀ hlam hδ hB hBS
  have hDL : D ⊆ L := fun y hy => (Φ.gauge_eq_one_iff hlam hδ y).2 (joinSet_mono_right hBS hy)
  have hCD : ∀ x ∈ C ∩ L, x ∉ closure (L \ D) := fun x hx =>
    Φ.notMem_closure_compl_joinSet hm₀ hd2 hlam hδ hB hBS (hAB (hCA ▸ hx))
  have hAL : A ⊆ L := by rw [← hCA]; exact inter_subset_right
  have hCA' : C ∩ L = A := hCA
  -- the three filters
  have h5 := eventually_weberLemma5Props Φ hm₀ hd2 hlam hδ hc hg0 hg1 f b σ τ T hcolA hCA hψpl hψ0
    hψZ hE hB hBS hAB hY hBσ hBτ hX hTc hTC hTN K hstar hz₀
  -- b): `V = Vτ`
  have hDVτ : IsProperBallPair (d - 1) (#τ - #(σ ∩ τ) - 1) D (D ∩ Vτ) := by
    rw [Φ.joinSet_base_inter_of_link hlam hδ hBS hVτL hΛτS]
    exact Φ.isProperBallPair_joinSet_base_link hm₀ hlam hδ hBτ hBS
  have hbτ := eventually_unionCollar_properPair Φ hm₀ hlam hδ hR0 hc hg0 hcol hCQ hCG
    (hCA' ▸ hcolA) hψpl hψ0 hψZ hψκ (by rw [hCA']; exact hlow) (by rw [hCA']; exact hint)
    hE hDb.1 hDL hCD (k := #τ - #(σ ∩ τ) - 1) (by omega) (V := Vτ)
    (by rw [show #τ - #(σ ∩ τ) - 1 + 1 = #τ - #(σ ∩ τ) by omega]; exact hVτ) hVτQ hcVτ
    (by rw [hVτL]; exact hVτLm) hcolVτ
    (by rw [hCA', show #τ - #(σ ∩ τ) - 1 + 1 = #τ - #(σ ∩ τ) by omega]; exact hintVτ)
    (by rw [hCA']; exact hcolLVτ) (by rw [hCA', hVτL]; exact hintLVτ) hDVτ
  -- c): `V = f(face σ)`
  have hDVσ : IsProperBallPair (d - 1) (#σ - 2) D (D ∩ f '' face σ) := by
    rw [Φ.joinSet_base_inter_of_join hlam hδ hBS hVσL hΛσS]
    have h := Φ.isProperBallPair_joinSet_base_join hm₀ hlam hδ hBσ hBS
    rwa [show Fintype.card ι - 1 + (#σ - #(σ ∩ τ) - 1) = #σ - 2 by omega] at h
  have hVσL' : L ∩ f '' face σ = joinSet (Φ.base lam) Λσ := by rw [Set.inter_comm]; exact hVσL
  have hbσ := eventually_unionCollar_properPair Φ hm₀ hlam hδ hR0 hc hg0 hcol hCQ hCG
    (hCA' ▸ hcolA) hψpl hψ0 hψZ hψκ (by rw [hCA']; exact hlow) (by rw [hCA']; exact hint)
    hE hDb.1 hDL hCD (k := #σ - 2) (by omega) (V := f '' face σ)
    (by rw [show #σ - 2 + 1 = #σ - 1 by omega]; exact hVσ) hVσQ hcVσ
    (by rw [hVσL']; exact hVσLm) hcolVσ
    (by rw [hCA', show #σ - 2 + 1 = #σ - 1 by omega]; exact hintVσ)
    (by rw [hCA']; exact hcolLVσ) (by rw [hCA', hVσL']; exact hintLVσ) hDVσ
  filter_upwards [h5, hbτ, hbσ] with ε h5ε hbτε hbσε
  intro η hη hη2
  obtain ⟨hdouble, hstar', himp⟩ := h5ε η hη hη2
  set J := weberE G R ψ ε ∪ κ '' (D ×ˢ Icc 0 η) with hJdef
  have hJG : J ⊆ {y | 1 ≤ G y} := unionCollar_subset_ge hc hg0 (by linarith) hDL
  have hb : IsProperBallPair d (#τ - #(σ ∩ τ)) J
      (J ∩ f '' outerSlice (face τ) b {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
        (fun x => Φ.gauge lam δ (f x))) := by
    have h := hbτε η hη hη2
    rw [show #τ - #(σ ∩ τ) - 1 + 1 = #τ - #(σ ∩ τ) by omega] at h
    have he : J ∩ Vτ = J ∩ f '' outerSlice (face τ) b {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
        (fun x => Φ.gauge lam δ (f x)) := by
      rw [← hVτG]
      ext y
      exact ⟨fun h => ⟨h.1, h.2, hJG h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩
    rwa [he] at h
  have hcσ : IsProperBallPair d (#σ - 1) J (J ∩ f '' (face σ ∩ {x | 1 ≤ Φ.gauge lam δ (f x)})) := by
    have h := hbσε η hη hη2
    rw [show #σ - 2 + 1 = #σ - 1 by omega] at h
    have he : J ∩ f '' face σ = J ∩ f '' (face σ ∩ {x | 1 ≤ Φ.gauge lam δ (f x)}) := by
      ext y
      refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, image_mono inter_subset_left h.2⟩⟩
      obtain ⟨x, hx, rfl⟩ := h.2
      exact ⟨x, ⟨hx, hJG h.1⟩, rfl⟩
    rwa [he] at h
  have hP := himp hb hcσ
  exact ⟨hP, ⟨hdouble, hstar', weberLemma5Extra_frontier Φ hlam hδ hd2 K f b σ τ T hP⟩⟩

end TopComb.HW
