module

public import TopComb.LogPath.Route
public import TopComb.LogPath.Filling

/-!
# Binary search, routing and the first two lifts

Steps 2 and 3 of the log-path algorithm in §5 of arXiv:2512.08652v2.
Each available generator is routed to the last copy of its own cell
whose first coordinate fits the requested grade. On the augmentation
kernel these target copies cancel.
-/

@[expose] public section

noncomputable section

open TopComb.PathResolution TopComb.BigradedReduction

namespace TopComb.LogPath

section Search

variable (p : ℕ → Prop) [DecidablePred p]

/-- Greedy binary search for the largest feasible index. -/
def search : ℕ → ℕ → ℕ
  | 0, a => a
  | n+1, a => search n (if p (a + 2^n) then a + 2^n else a)

theorem search_spec (hm : ∀ {i j}, i ≤ j → p j → p i) (n a : ℕ) (ha : p a) :
    p (search p n a) ∧ ∀ j < a + 2^n, p j → j ≤ search p n a := by
  induction n generalizing a with
  | zero =>
    rw [search,pow_zero]
    exact ⟨ha,fun _ h _ => Nat.le_of_lt_succ h⟩
  | succ n ih =>
    rw [search,pow_succ]
    split
    next h =>
      exact ⟨(ih _ h).1,fun j hj hp => (ih _ h).2 j (by omega) hp⟩
    next h =>
      exact ⟨(ih _ ha).1,fun j _ hp => (ih _ ha).2 j
        (lt_of_not_ge fun hle => h (hm hle hp)) hp⟩

end Search

variable {I : Type} (A : Staircase I)

/-- Binary search uses one comparison per bit of the number of copies. -/
def index (s : Grade) (c : I) : Fin (A.last c + 1) :=
  (site A c (search (fun j => j ≤ A.last c ∧ (A.birth (site A c j)).1 ≤ s.1)
    (levels (A.last c+1)) 0)).2

theorem index_le {s : Grade} {c : I} (h : A.present c s) :
    A.grade c (index A s c) ≤ s := by
  obtain ⟨j,hj⟩ := h
  let p := fun i => i ≤ A.last c ∧ (A.birth (site A c i)).1 ≤ s.1
  have hm {i k} (hik : i ≤ k) (hk : p k) : p i :=
    ⟨hik.trans hk.1,((A.increasing c).monotone
      (show (site A c i).2 ≤ (site A c k).2 from min_le_min_right _ hik)).trans hk.2⟩
  have hp : p j.val := by
    refine ⟨Nat.le_of_lt_succ j.isLt,?_⟩
    rw [site_eq]
    exact hj.1
  obtain ⟨h₁,h₂⟩ := search_spec p hm (levels (A.last c+1)) 0 (hm (Nat.zero_le _) hp)
  have hh := h₂ j.val (by
    rw [zero_add]
    exact j.isLt.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)) hp
  exact ⟨h₁.2, ((A.decreasing c).antitone
    (show j ≤ index A s c from le_min hh (Nat.le_of_lt_succ j.isLt))).trans hj.2⟩

/-- The choices for `f⁰` in Step 2. -/
def selection (B : Bifiltration I) : B.Selection where
  index g c := LogPath.index B.shape (B.shape.birth g) c
  le g c hc := index_le _ (B.filtered _ c hc g.2)

/-- Route each generator to the chosen copy at a given grade. -/
def routes (s : Grade) : Vec A.Gen →ₗ[K] Vec (Edge A) :=
  columns fun g => path A g.1 g.2 (index A s g.1)

theorem p₁_routes (s : Grade) {x : Vec A.Gen} (h : A.aug x = 0) :
    p₁ A (routes A s x) = x := by
  let u := columns (fun c => unit (I := A.Gen) ⟨c,index A s c⟩)
  have he : (p₁ A).comp (routes A s) = LinearMap.id + u.comp A.aug := by
    apply eq_of_unit
    intro g
    simp only [LinearMap.comp_apply,routes,columns_unit,LinearMap.add_apply,
      LinearMap.id_apply,Staircase.aug_unit,u]
    exact (path_spec A g.1 g.2 (index A s g.1) le_sup_left le_sup_right).1
  change ((p₁ A).comp (routes A s)) x = _
  rw [he,LinearMap.add_apply,LinearMap.comp_apply,h,map_zero,add_zero,LinearMap.id_apply]

theorem routes_mem {x : Vec A.Gen} {i : ℤ} {s : Grade} (h : x ∈ A.generators i s) :
    routes A s x ∈ edges A i s := by
  refine map_supported _ (fun g hg => ?_) h
  rw [routes,columns_unit,← hg.1]
  exact (path_spec A g.1 g.2 (index A s g.1) hg.2 (index_le A ⟨g.2,hg.2⟩)).2.1

theorem routes_sparse (s : Grade) {k : ℕ} (hk : ∀ c, A.last c + 1 ≤ k) :
    Sparse (routes A s) (2 * levels k) := by
  intro g
  rw [routes,columns_unit]
  exact (path_spec A g.1 g.2 (index A s g.1) le_sup_left le_sup_right).2.2.trans
    (Nat.mul_le_mul_left _ (levels_mono (hk g.1)))

variable {A} {B : Bifiltration I} (P : B.Selection)

/-- The lift `f¹`, obtained by routing the lifted endpoints. -/
def first : Vec (Edge B.shape) →ₗ[K] Vec (Edge B.shape) :=
  columns fun e => routes B.shape e.birth (P.zeroth (p₁ B.shape (unit e)))

/-- The correction `h⁰` for the boundary square. -/
def correct : Vec B.shape.Gen →ₗ[K] Vec (Edge B.shape) :=
  columns fun g => routes B.shape (B.shape.birth g) (P.zeroth (P.zeroth (unit g)))

@[simp] theorem p₁_first (x : Vec (Edge B.shape)) :
    p₁ B.shape (first P x) = P.zeroth (p₁ B.shape x) := by
  suffices (p₁ B.shape).comp (first P) = P.zeroth.comp (p₁ B.shape) from
    LinearMap.congr_fun this x
  apply eq_of_unit
  intro e
  rw [LinearMap.comp_apply,first,columns_unit,LinearMap.comp_apply]
  exact p₁_routes _ _ (by rw [P.aug_zeroth,aug_p₁,map_zero])

@[simp] theorem p₁_correct (x : Vec B.shape.Gen) :
    p₁ B.shape (correct P x) = P.zeroth (P.zeroth x) := by
  suffices (p₁ B.shape).comp (correct P) = P.zeroth.comp P.zeroth from
    LinearMap.congr_fun this x
  apply eq_of_unit
  intro g
  rw [LinearMap.comp_apply,correct,columns_unit,LinearMap.comp_apply]
  exact p₁_routes _ _ (P.aug_square _)

theorem first_mem {x : Vec (Edge B.shape)} {i : ℤ} {s : Grade} (h : x ∈ edges B.shape i s) :
    first P x ∈ edges B.shape (i-1) s := by
  refine map_supported _ (fun e he => ?_) h
  rw [first,columns_unit]
  exact piece_mono _ _ _ he.2 (routes_mem _ (P.zeroth_mem
    (p₁_mem _ (unit_mem_piece he.1 le_rfl))))

theorem correct_mem {x : Vec B.shape.Gen} {i : ℤ} {s : Grade} (h : x ∈ B.shape.generators i s) :
    correct P x ∈ edges B.shape (i-1-1) s := by
  refine map_supported _ (fun g hg => ?_) h
  rw [correct,columns_unit]
  exact piece_mono _ _ _ hg.2 (routes_mem _ (P.zeroth_mem
    (P.zeroth_mem (unit_mem_piece hg.1 le_rfl))))

end TopComb.LogPath
