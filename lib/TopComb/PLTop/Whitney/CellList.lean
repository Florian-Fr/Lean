module

public import TopComb.PLTop.Whitney.CellBuild

@[expose] public section

/-!
# Cell chains as lists (C2♭)

A list of cells, each with its parameter interval, its frames, the column that changes and its
local structure. `ChainOK` says that consecutive cells match up and each cell is good; chains
concatenate (`ChainOK.append`, `ChainOK.flatMap_range`), and a chain from `0` to `1` gives the
step frame of `collar_of_cells` (`exists_steps_of_chainOK`).
-/

noncomputable section

open Set Filter Topology Metric Matrix

namespace TopComb

variable {p q d : ℕ}

/-- One cell of a chain. -/
structure Cell (d p q : ℕ) where
  s₀ : ℝ
  s₁ : ℝ
  M₀ : Matrix (Fin d) (Fin p) ℝ
  M₁ : Matrix (Fin d) (Fin p) ℝ
  col : Fin p
  C : CellData d q

/-- A good chain of cells from `(a, Ma)` to `(b, Mb)`. -/
def ChainOK (h : p + q = d) (G : (Fin q → ℝ) → Fin d → ℝ) (γ : ℝ → Fin q → ℝ) :
    List (Cell d p q) → ℝ → ℝ → Matrix (Fin d) (Fin p) ℝ → Matrix (Fin d) (Fin p) ℝ → Prop
  | [], a, b, Ma, Mb => a = b ∧ Ma = Mb
  | c :: l, a, b, Ma, Mb => c.s₀ = a ∧ c.M₀ = Ma ∧ c.s₀ < c.s₁ ∧ EqOffCol c.M₀ c.M₁ c.col ∧
      CellGood h G γ c.s₀ c.s₁ c.M₀ c.M₁ c.C ∧ ChainOK h G γ l c.s₁ b c.M₁ Mb

variable {h : p + q = d} {G : (Fin q → ℝ) → Fin d → ℝ} {γ : ℝ → Fin q → ℝ}

theorem ChainOK.append {l₁ l₂ : List (Cell d p q)} {a b c : ℝ}
    {Ma Mb Mc : Matrix (Fin d) (Fin p) ℝ} (h₁ : ChainOK h G γ l₁ a b Ma Mb)
    (h₂ : ChainOK h G γ l₂ b c Mb Mc) : ChainOK h G γ (l₁ ++ l₂) a c Ma Mc := by
  induction l₁ generalizing a Ma with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h₁
    exact h₂
  | cons x l ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h₁
    exact ⟨h1, h2, h3, h4, h5, ih h6⟩

theorem ChainOK.flatMap_range {seg : ℕ → List (Cell d p q)} {e : ℕ → ℝ}
    {F : ℕ → Matrix (Fin d) (Fin p) ℝ} {m : ℕ}
    (hseg : ∀ j < m, ChainOK h G γ (seg j) (e j) (e (j + 1)) (F j) (F (j + 1))) :
    ChainOK h G γ ((List.range m).flatMap seg) (e 0) (e m) (F 0) (F m) := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact (ih fun j hj => hseg j (by omega)).append (hseg m (by omega))

/-- The cells of a good chain, read off by index. -/
theorem ChainOK.get {l : List (Cell d p q)} {a b : ℝ} {Ma Mb : Matrix (Fin d) (Fin p) ℝ}
    (hl : ChainOK h G γ l a b Ma Mb) :
    (∀ k (hk : k < l.length), l[k].s₀ < l[k].s₁ ∧ EqOffCol l[k].M₀ l[k].M₁ l[k].col ∧
      CellGood h G γ l[k].s₀ l[k].s₁ l[k].M₀ l[k].M₁ l[k].C ∧
      (∀ hk' : k + 1 < l.length, l[k].s₁ = l[k + 1].s₀ ∧ l[k].M₁ = l[k + 1].M₀) ∧
      (k + 1 = l.length → l[k].s₁ = b ∧ l[k].M₁ = Mb)) ∧
    (∀ h0 : 0 < l.length, l[0].s₀ = a ∧ l[0].M₀ = Ma) ∧ (l = [] → a = b ∧ Ma = Mb) := by
  induction l generalizing a Ma with
  | nil => exact ⟨fun k hk => absurd hk (by simp), fun h0 => absurd h0 (by simp), fun _ => hl⟩
  | cons x l ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hl
    obtain ⟨ihk, ih0, ihnil⟩ := ih h6
    refine ⟨fun k hk => ?_, fun _ => ⟨h1, h2⟩, fun h => absurd h (List.cons_ne_nil _ _)⟩
    rcases k with _ | k
    · refine ⟨h3, h4, h5, fun hk' => ?_, fun hk' => ?_⟩
      · obtain ⟨e1, e2⟩ := ih0 (by simpa using hk')
        exact ⟨e1.symm, e2.symm⟩
      · have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hk')
        exact ihnil this
    · obtain ⟨a1, a2, a3, a4, a5⟩ := ihk k (by simpa using hk)
      exact ⟨a1, a2, a3, fun hk' => a4 (by simpa using hk'), fun hk' => a5 (by simpa using hk')⟩

/-- **The cells of a good chain from `0` to `1`, as sequences.** The parameters `σ k`, frames
`M k`, columns `col k` and cell data `C k` of the `R` cells of the chain, with `σ` increasing
from `0` to `1`, consecutive frames differing in one column, and every cell good; the step frame
`stepsOfCells R σ M col` starts at `P₀` and ends at `P₁`; the `k`-th cell is a cell of the list.
(The common preparation of `exists_steps_of_chainOK`, `exists_steps_margin_of_chainOK` and
`Push.exists_steps_track`.) -/
theorem exists_cells_of_chainOK {l : List (Cell d p q)} {P₀ P₁ : Matrix (Fin d) (Fin p) ℝ}
    (hl : ChainOK h G γ l 0 1 P₀ P₁) :
    ∃ (R : ℕ) (σ : ℕ → ℝ) (M : ℕ → Matrix (Fin d) (Fin p) ℝ) (col : ℕ → Fin p)
      (C : ℕ → CellData d q), σ 0 = 0 ∧ σ R = 1 ∧ (∀ k < R, σ k < σ (k + 1)) ∧
      (∀ k < R, EqOffCol (M k) (M (k + 1)) (col k)) ∧
      (∀ k < R, CellGood h G γ (σ k) (σ (k + 1)) (M k) (M (k + 1)) (C k)) ∧
      (stepsOfCells R σ M col).N₀ = P₀ ∧ (stepsOfCells R σ M col).Nend = P₁ ∧ 0 < R ∧
      ∀ k < R, ∃ c ∈ l, σ k = c.s₀ ∧ M k = c.M₀ ∧ σ (k + 1) = c.s₁ ∧ M (k + 1) = c.M₁ := by
  obtain ⟨hk, h0, hnil⟩ := hl.get
  have hlen : 0 < l.length := by
    rcases Nat.eq_zero_or_pos l.length with h' | h'
    · have := (hnil (List.eq_nil_of_length_eq_zero h')).1
      norm_num at this
    · exact h'
  set R := l.length
  let σ : ℕ → ℝ := fun k => if hk : k < R then l[k].s₀ else 1
  let M : ℕ → Matrix (Fin d) (Fin p) ℝ := fun k => if hk : k < R then l[k].M₀ else P₁
  let col : ℕ → Fin p := fun k => if hk : k < R then l[k].col else l[0].col
  let C : ℕ → CellData d q := fun k => if hk : k < R then l[k].C else l[0].C
  have hσ1 : ∀ k (hk : k < R), σ (k + 1) = l[k].s₁ ∧ M (k + 1) = l[k].M₁ := by
    intro k hk'
    obtain ⟨-, -, -, a4, a5⟩ := hk k hk'
    by_cases hk1 : k + 1 < R
    · simp only [σ, M, hk1, dite_true]
      exact ⟨(a4 hk1).1.symm, (a4 hk1).2.symm⟩
    · have := a5 (by omega)
      simp only [σ, M, hk1, dite_false]
      exact ⟨this.1.symm, this.2.symm⟩
  have hσk : ∀ k (hk : k < R), σ k = l[k].s₀ ∧ M k = l[k].M₀ ∧ col k = l[k].col ∧
      C k = l[k].C := by
    intro k hk'
    simp [σ, M, col, C, hk']
  have hσ0 : σ 0 = 0 := by rw [(hσk 0 hlen).1, (h0 hlen).1]
  have hM0 : M 0 = P₀ := by rw [(hσk 0 hlen).2.1, (h0 hlen).2]
  have hσR : σ R = 1 := by simp [σ]
  have hMR : M R = P₁ := by simp [M]
  have hσ : ∀ k < R, σ k < σ (k + 1) := by
    intro k hk'
    rw [(hσk k hk').1, (hσ1 k hk').1]
    exact (hk k hk').1
  have hcol : ∀ k < R, EqOffCol (M k) (M (k + 1)) (col k) := by
    intro k hk'
    rw [(hσk k hk').2.1, (hσ1 k hk').2, (hσk k hk').2.2.1]
    exact (hk k hk').2.1
  have hcell : ∀ k < R, CellGood h G γ (σ k) (σ (k + 1)) (M k) (M (k + 1)) (C k) := by
    intro k hk'
    rw [(hσk k hk').1, (hσ1 k hk').1, (hσk k hk').2.1, (hσ1 k hk').2, (hσk k hk').2.2.2]
    exact (hk k hk').2.2.1
  refine ⟨R, σ, M, col, C, hσ0, hσR, hσ, hcol, hcell, hM0, ?_, hlen, fun k hk =>
    ⟨l[k]'hk, List.getElem_mem _, (hσk k hk).1, (hσk k hk).2.1, (hσ1 k hk).1, (hσ1 k hk).2⟩⟩
  have := mix_stepsOfCells (σ := σ) hcol (show R - 1 < R by omega) (fun _ => 1)
    (fun _ _ => rfl) (fun k' hk' => absurd hk' (by omega))
  rw [sub_self, zero_smul, zero_add, one_smul, Nat.sub_add_cancel hlen, hMR] at this
  exact this

/-- **A good chain of cells from `0` to `1` gives a step frame whose pushed collar misses
`G(K)`.** -/
theorem exists_steps_of_chainOK {K : Set (Fin q → ℝ)} (hK : IsCompact K)
    (hGc : ContinuousOn G K) (hinj : InjOn G K) (hγ : ContinuousOn γ (Icc 0 1))
    (hγK : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ K) {l : List (Cell d p q)}
    {P₀ P₁ : Matrix (Fin d) (Fin p) ℝ} (hl : ChainOK h G γ l 0 1 P₀ P₁) :
    ∃ S : Steps d p, S.N₀ = P₀ ∧ S.Nend = P₁ ∧ (∀ k, 0 < S.a k ∧ S.a k < S.b k ∧ S.b k < 1) ∧
      ∃ r₀ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : Fin p → ℝ, z ≠ 0 → ‖z‖ ≤ r₀ → (∀ i, |z i| ≤ 1) →
        ∀ v ∈ K, G v ≠ G (γ s) + S.disp s z := by
  obtain ⟨R, σ, M, col, C, hσ0, hσR, hσ, hcol, hcell, hN₀, hNend, -⟩ := exists_cells_of_chainOK hl
  obtain ⟨hab, r₀, hr₀, hcol'⟩ := collar_of_cells h hK hGc hinj hγ hγK hσ0 hσR hσ hcol hcell
  exact ⟨stepsOfCells R σ M col, hN₀, hNend, hab, r₀, hr₀, hcol'⟩

/-- The cell data of a ball on which `G` is a single affine map. -/
def CellData.single (c : Fin q → ℝ) (ρ : ℝ) (A : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)) :
    CellData d q :=
  ⟨c, ρ, ContinuousAffineMap.const ℝ _ 0, A, A⟩

theorem CellGood.single {c : Fin q → ℝ} {ρ : ℝ} {A : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)}
    (hA : ∀ x ∈ ball c ρ, G x = A x) {s₀ s₁ : ℝ} (hmem : ∀ s ∈ Icc s₀ s₁, γ s ∈ ball c ρ)
    {M₀ M₁ : Matrix (Fin d) (Fin p) ℝ} (h₀ : 0 < (blk h M₀ (linMat A)).det)
    (h₁ : 0 < (blk h M₁ (linMat A)).det) :
    CellGood h G γ s₀ s₁ M₀ M₁ (CellData.single c ρ A) where
  mem := hmem
  two x hx := ⟨fun _ => hA x hx, fun _ => hA x hx⟩
  rank := ⟨0, 0, by simp [CellData.single]⟩
  det₀₁ := h₀
  det₀₂ := h₀
  det₁₁ := h₁
  det₁₂ := h₁

/-- **A transition**: a chain of frames complementary to one sheet, spread over a parameter
window on which `G` is that sheet. -/
theorem exists_chainOK_transition (hp : 0 < p) {c : Fin q → ℝ} {ρ : ℝ}
    {A : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)} (hA : ∀ x ∈ ball c ρ, G x = A x) {u u' : ℝ}
    (huu : u < u') (hmem : ∀ s ∈ Icc u u', γ s ∈ ball c ρ) {Q Q' : Matrix (Fin d) (Fin p) ℝ}
    (hQ : 0 < (blk h Q (linMat A)).det) (hQ' : 0 < (blk h Q' (linMat A)).det) :
    ∃ l, ChainOK h G γ l u u' Q Q' := by
  classical
  obtain ⟨r, M, hM0, hMr, hstep, hdet⟩ := exists_frameChain h hQ hQ'
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  choose! col hcol using hstep
  set Δ := (u' - u) / (r + 1)
  have hΔ : 0 < Δ := div_pos (by linarith) (by positivity)
  set e : ℕ → ℝ := fun i => if i = r + 1 then u' else u + i * Δ
  set F : ℕ → Matrix (Fin d) (Fin p) ℝ := fun i => M (min i r)
  set cl : ℕ → Fin p := fun i => if i < r then col i else ⟨0, hp⟩
  have he : ∀ i, e i = u + i * Δ := by
    intro i
    by_cases hi : i = r + 1
    · have hrΔ : ((r + 1 : ℕ) : ℝ) * Δ = u' - u := by
        simp only [Δ]; push_cast; field_simp
      simp only [e, hi, ite_true]
      rw [hrΔ]; ring
    · simp [e, hi]
  have hemem : ∀ i ≤ r, Icc (e i) (e (i + 1)) ⊆ Icc u u' := by
    intro i hi s hs
    rw [he, he] at hs
    constructor
    · nlinarith [hs.1, hΔ, (show (0 : ℝ) ≤ i by positivity)]
    · have h1 : u + ((i + 1 : ℕ) : ℝ) * Δ ≤ u + ((r + 1 : ℕ) : ℝ) * Δ := by
        gcongr
      have h2 : u + ((r + 1 : ℕ) : ℝ) * Δ = u' := by rw [← he]; simp [e]
      linarith [hs.2]
  have hF0 : F 0 = Q := by simp [F, hM0]
  have hFr : F (r + 1) = Q' := by simp [F, hMr]
  have hdetF : ∀ i, 0 < (blk h (F i) (linMat A)).det := fun i => hdet _ (min_le_right _ _)
  refine ⟨(List.range (r + 1)).flatMap fun i =>
    [⟨e i, e (i + 1), F i, F (i + 1), cl i, CellData.single c ρ A⟩], ?_⟩
  have := ChainOK.flatMap_range (h := h) (G := G) (γ := γ) (e := e) (F := F) (m := r + 1)
    (seg := fun i => [⟨e i, e (i + 1), F i, F (i + 1), cl i, CellData.single c ρ A⟩]) ?_
  · rwa [show e 0 = u by simp [he], hF0, show e (r + 1) = u' by simp [e], hFr] at this
  intro i hi
  refine ⟨rfl, rfl, ?_, ?_, CellGood.single hA (fun s hs => hmem s (hemem i (by omega) hs))
    (hdetF i) (hdetF (i + 1)), rfl, rfl⟩
  · rw [he, he]; push_cast; linarith
  · by_cases hir : i < r
    · simp only [F, cl, hir, ite_true, min_eq_left hir.le, min_eq_left (show i + 1 ≤ r by omega)]
      exact hcol i hir
    · have : i = r := by omega
      subst this
      simp only [F, cl, lt_irrefl, ite_false, min_self, min_eq_right (Nat.le_succ _)]
      intro a b _
      rfl

end TopComb
