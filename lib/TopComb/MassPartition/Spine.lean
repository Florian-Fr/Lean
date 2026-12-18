module

public import TopComb.MassPartition.FreeComplex
public import TopComb.Nerve.Collapse
public import TopComb.MassPartition.WkDegree

@[expose] public section

/-!
# A codimension-one `W_k`-spine of `Z_{d,k}`

Let `N = Δ(T ∖ L)` (`chainCx (freeS d k)`) be the order complex of the faces of the triangulation
`T = tri d k` of `(S^d)^k` that are not in the subcomplex `L = lcx d k` of `Y^{>1}`
(`MassPartition/FreeComplex.lean`). Its top faces are the full flags `{v} ⊂ {v, e₁} ⊂ ⋯` of a
maximal chain `c = {e₀, …, e_{dk}}` of `T` with `v = e₀` not in `D = ⋃ D^±_{sr}` (`DD d k`, the
vertices with two blocks equal or opposite). Such a flag has the free facet obtained by dropping
`{v}` when `e₁ ∈ D`. Every flag is joined to such a flag through thin facets
(`Collapse.exists_retraction_flags`):

* if `c` meets `D`, exchange consecutive entries to bring the first element of `D` to position `1`;
* otherwise flip the maximal chain at the last position (`c ∖ {x}` lies in exactly two maximal
  chains when `x` is not the least element): with `b`, `t` the least and largest elements of `c`
  and `j` a coordinate where the blocks `s₀`, `s₁` of `t` differ, change the sign of `t` at a
  coordinate `q = (s₀ or s₁, j)` not used by `b`, after moving the first element of `c` that uses
  `q` up to the top (`Spine.phi` decreases: the number of mismatches, then the number of elements
  using `q`). When the blocks of `t` agree, `t ∈ D`.

The rank `rk x` (number of nonzero coordinates) runs through `k, …, k(d + 1)` along a maximal
chain, which locates the flips.

* `exists_spine`: `N` retracts `W_k`-equivariantly onto an invariant subcomplex `X` with faces of
  at most `dk` vertices (dimension `dk − 1`), for `k ≥ 2`, `d ≥ 1`;
* `eq_one_of_smul_eq`: `W_k` acts freely on the faces of `T` outside `L`.

This is step 3 of the plan for Theorem 6.1 of arXiv:1502.02975 (Section 6).
-/

noncomputable section

open Finset TopComb.AKS TopComb.ProductChains TopComb.ComplementDual TopComb.Collapse Classical
  Pointwise

namespace TopComb.MassPartition

variable {d k : ℕ}

/-! ## Freeness -/

theorem pAct_bary (g : Wk k) (σ : Finset (Cell d k)) : pAct g (bary σ) = bary (g • σ) := by
  funext c
  simp only [pAct, bary, card_smul_finset, Finset.inv_smul_mem_iff]

/-- **`W_k` acts freely on the faces of `T` outside `L`.** -/
theorem eq_one_of_smul_eq [NeZero k] {σ : Finset (Cell d k)} (hσ : σ ∈ freeS d k) {g : Wk k}
    (hg : g • σ = σ) : g = 1 := by
  by_contra h1
  let z : Realization (tri d k) := ⟨bary σ, bary_mem hσ.1⟩
  have hz : triHomeo d k z ∈ freeConfig d k := by
    rw [mem_freeConfig_triHomeo_iff]
    change supp (bary σ) ∉ lcx d k
    rw [supp_bary hσ.1.1.1]
    exact hσ.2
  have hfix : wkAct g (triHomeo d k z) = triHomeo d k z := by
    rw [← triHomeo_pAct]
    congr 1
    apply Subtype.ext
    change pAct g (bary σ) = bary σ
    rw [pAct_bary, hg]
  exact not_mem_freeConfig_of_wkAct_eq h1 hfix hz

/-! ## Ranks -/

namespace Spine

theorem vee_eq_neg {a b : Vee} (ha : a ≠ .zero) (hb : b ≠ .zero) (h : a ≠ b) : a = -b := by
  revert ha hb h
  cases a <;> cases b <;> decide

theorem vee_neg_ne_zero {a : Vee} (h : a ≠ .zero) : -a ≠ .zero := by
  revert h
  cases a <;> decide

theorem le_iff_coord {x y : Cell d k} : x ≤ y ↔ ∀ s j, x s j = .zero ∨ x s j = y s j := by
  simp only [Pi.le_def, Vee.le_def]

/-- The nonzero coordinates of a vertex. -/
def nz (x : Cell d k) : Finset (Fin k × Fin (d + 1)) := univ.filter fun q => x q.1 q.2 ≠ .zero

theorem mem_nz {x : Cell d k} {q : Fin k × Fin (d + 1)} : q ∈ nz x ↔ x q.1 q.2 ≠ .zero := by
  simp [nz]

/-- The rank of a vertex: the number of nonzero coordinates. -/
def rk (x : Cell d k) : ℕ := (nz x).card

theorem coord_eq_of_le {x y : Cell d k} (h : x ≤ y) {s : Fin k} {j : Fin (d + 1)}
    (hx : x s j ≠ .zero) : y s j = x s j :=
  ((le_iff_coord.1 h s j).resolve_left hx).symm

theorem nz_mono {x y : Cell d k} (h : x ≤ y) : nz x ⊆ nz y := fun q hq => by
  rw [mem_nz] at hq ⊢
  rw [coord_eq_of_le h hq]
  exact hq

/-- Two vertices below `z` with the same nonzero coordinates are equal. -/
theorem eq_of_le_of_nz {x y z : Cell d k} (hx : x ≤ z) (hy : y ≤ z) (h : nz x = nz y) :
    x = y := by
  funext s j
  by_cases h1 : x s j = .zero
  · have : y s j = .zero := by
      by_contra h2
      have : (s, j) ∈ nz x := h ▸ mem_nz.2 h2
      exact (mem_nz.1 this) h1
    rw [h1, this]
  · have h2 : y s j ≠ .zero := mem_nz.1 (h ▸ mem_nz.2 h1 : (s, j) ∈ nz y)
    rw [← coord_eq_of_le hx h1, ← coord_eq_of_le hy h2]

theorem rk_lt {x y : Cell d k} (h : x ≤ y) (hne : x ≠ y) : rk x < rk y :=
  card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨nz_mono h, fun h' => hne (eq_of_le_of_nz h le_rfl h')⟩)

theorem exists_ne_zero {x : Cell d k} (hx : ∀ s, x s ≠ qbot) (s : Fin k) :
    ∃ j, x s j ≠ .zero := by
  by_contra h
  push Not at h
  exact hx s (funext h)

theorem k_le_rk {x : Cell d k} (hx : ∀ s, x s ≠ qbot) : k ≤ rk x := by
  choose f hf using exists_ne_zero hx
  have : (univ.image fun s => (s, f s)).card = k := by
    rw [card_image_of_injective _ (fun a b h => (Prod.ext_iff.1 h).1), card_univ,
      Fintype.card_fin]
  have h2 : (univ.image fun s => (s, f s)).card ≤ rk x := card_le_card fun q hq => by
    obtain ⟨s, -, rfl⟩ := mem_image.1 hq
    exact mem_nz.2 (hf s)
  omega

theorem rk_le (x : Cell d k) : rk x ≤ k * (d + 1) :=
  (card_le_univ _).trans (by simp)

theorem nz_eq_univ {x : Cell d k} (h : rk x = k * (d + 1)) : nz x = univ :=
  eq_univ_of_card _ (by rw [← rk, h]; simp)

/-- A vertex of rank `k` without zero block has one nonzero coordinate in each block. -/
theorem eq_of_rk_eq {x : Cell d k} (hx : ∀ s, x s ≠ qbot) (hr : rk x = k) {s : Fin k}
    {j j' : Fin (d + 1)} (hj : x s j ≠ .zero) (hj' : x s j' ≠ .zero) : j = j' := by
  by_contra hne
  choose f hf using exists_ne_zero hx
  let g : Fin k → Fin k × Fin (d + 1) := fun s' => if s' = s then (s, j) else (s', f s')
  have hg1 : ∀ s', (g s').1 = s' := fun s' => by
    simp only [g]
    split_ifs with h
    · exact h.symm
    · rfl
  have hg : Function.Injective g := fun a b h => by rw [← hg1 a, ← hg1 b, h]
  have hsub : insert (s, j') (univ.image g) ⊆ nz x := by
    intro q hq
    rcases mem_insert.1 hq with rfl | hq
    · exact mem_nz.2 hj'
    · obtain ⟨s', -, rfl⟩ := mem_image.1 hq
      simp only [g]
      split_ifs with h
      · exact mem_nz.2 hj
      · exact mem_nz.2 (hf s')
  have hnot : (s, j') ∉ univ.image g := by
    intro hq
    obtain ⟨s', -, h'⟩ := mem_image.1 hq
    have h1 : s' = s := (hg1 s').symm.trans (congrArg Prod.fst h')
    subst h1
    simp only [g, ↓reduceIte] at h'
    exact hne (Prod.ext_iff.1 h').2
  have := card_le_card hsub
  rw [card_insert_of_notMem hnot, card_image_of_injective _ hg, card_univ, Fintype.card_fin]
    at this
  unfold rk at hr
  omega

/-! ## Maximal chains of `T` -/

theorem rk_injOn {c : Finset (Cell d k)} (hc : c ∈ tri d k) {x y : Cell d k} (hx : x ∈ c)
    (hy : y ∈ c) (h : rk x = rk y) : x = y := by
  by_contra hne
  rcases hc.1.2 hx hy hne with h' | h'
  · exact absurd h (rk_lt h' hne).ne
  · exact absurd h (rk_lt h' (Ne.symm hne)).ne'

theorem le_of_rk_le {c : Finset (Cell d k)} (hc : c ∈ tri d k) {x y : Cell d k} (hx : x ∈ c)
    (hy : y ∈ c) (h : rk x ≤ rk y) : x ≤ y := by
  by_cases hne : x = y
  · exact hne.le
  rcases hc.1.2 hx hy hne with h' | h'
  · exact h'
  · exact absurd (rk_lt h' (Ne.symm hne)) (not_lt.2 h)

theorem exists_rk_eq {c : Finset (Cell d k)} (hc : c ∈ tri d k) (hcc : c.card = d * k + 1)
    {m : ℕ} (h1 : k ≤ m) (h2 : m ≤ k * (d + 1)) : ∃ x ∈ c, rk x = m := by
  have hinj : Set.InjOn rk (c : Set (Cell d k)) := fun x hx y hy h => rk_injOn hc hx hy h
  have hsub : c.image rk ⊆ Icc k (k * (d + 1)) := fun m hm => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hm
    exact mem_Icc.2 ⟨k_le_rk (hc.2 x hx), rk_le x⟩
  have heq : c.image rk = Icc k (k * (d + 1)) := eq_of_subset_of_card_le hsub (by
    rw [card_image_of_injOn hinj, hcc, Nat.card_Icc, Nat.mul_succ, Nat.mul_comm d k]
    omega)
  have : m ∈ c.image rk := heq ▸ mem_Icc.2 ⟨h1, h2⟩
  simpa using this

/-- The element of rank `m` of a chain. -/
def atR (c : Finset (Cell d k)) (m : ℕ) : Cell d k :=
  if h : ∃ x ∈ c, rk x = m then h.choose else fun _ _ => .zero

theorem atR_spec {c : Finset (Cell d k)} {m : ℕ} (h : ∃ x ∈ c, rk x = m) :
    atR c m ∈ c ∧ rk (atR c m) = m := by
  unfold atR
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

theorem atR_eq {c : Finset (Cell d k)} (hc : c ∈ tri d k) {x : Cell d k} (hx : x ∈ c) :
    atR c (rk x) = x :=
  rk_injOn hc (atR_spec ⟨x, hx, rfl⟩).1 hx (atR_spec ⟨x, hx, rfl⟩).2

/-- Replacing one element of a chain by an element comparable with the others. -/
theorem insert_erase_mem_tri {c : Finset (Cell d k)} (hc : c ∈ tri d k) {x x' : Cell d k}
    (hx' : ∀ s, x' s ≠ qbot) (hcomp : ∀ w ∈ c, w ≠ x → w ≤ x' ∨ x' ≤ w) :
    insert x' (c.erase x) ∈ tri d k := by
  refine ⟨⟨insert_nonempty _ _, ?_⟩, fun w hw => ?_⟩
  · rw [coe_insert]
    refine (hc.1.2.mono (coe_subset.2 (erase_subset _ _))).insert fun w hw hne => ?_
    have hw' := mem_erase.1 (mem_coe.1 hw)
    rcases hcomp w hw'.2 hw'.1 with h | h
    · exact Or.inr h
    · exact Or.inl h
  · rcases mem_insert.1 hw with rfl | hw
    · exact hx'
    · exact hc.2 w (mem_of_mem_erase hw)

/-! ## The vertices of `L` and the faces outside `L` -/

/-- The vertices of `L`: two blocks agree or are opposite. -/
def DD (d k : ℕ) : Set (Cell d k) := {c | ∃ s r, s ≠ r ∧ (c s = c r ∨ c s = -c r)}

/-- A face of `T` with a vertex outside `D` is not in `L`. -/
theorem mem_freeS_of {σ c : Finset (Cell d k)} (hc : c ∈ tri d k) (hσc : σ ⊆ c) {x : Cell d k}
    (hx : x ∈ σ) (hxD : x ∉ DD d k) : σ ∈ freeS d k := by
  refine ⟨⟨⟨⟨x, hx⟩, hc.1.2.mono (coe_subset.2 hσc)⟩, fun y hy => hc.2 y (hσc hy)⟩, ?_⟩
  rintro ⟨-, s, r, hsr, h | h⟩
  · exact hxD ⟨s, r, hsr, Or.inl (h x hx)⟩
  · exact hxD ⟨s, r, hsr, Or.inr (h x hx)⟩

theorem singleton_notMem_freeS {x : Cell d k} (hx : x ∈ DD d k) : {x} ∉ freeS d k := by
  rintro ⟨h1, h2⟩
  obtain ⟨s, r, hsr, h | h⟩ := hx
  · exact h2 ⟨h1, s, r, hsr, Or.inl fun c hc => (mem_singleton.1 hc) ▸ h⟩
  · exact h2 ⟨h1, s, r, hsr, Or.inr fun c hc => (mem_singleton.1 hc) ▸ h⟩

/-! ## Full flags of `T ∖ L` -/

theorem pre_last (e : Fin (d * k + 1) → Cell d k) : pre e (Fin.last _) = univ.image e := by
  rw [pre]
  congr 1
  exact eq_univ_of_forall fun i => mem_Iic.2 (Fin.le_last i)

theorem pre_zero (e : Fin (d * k + 1) → Cell d k) : pre e 0 = {e 0} := by
  ext x
  simp [mem_pre, eq_comm]

theorem isFull_of {e : Fin (d * k + 1) → Cell d k} (hinj : Function.Injective e)
    (hc : univ.image e ∈ tri d k) (h0 : e 0 ∉ DD d k) : IsFull (freeS d k) e :=
  ⟨hinj, fun _ => mem_freeS_of hc (image_subset_image (subset_univ _))
    (mem_pre.2 ⟨0, Fin.le_def.2 (Nat.zero_le _), rfl⟩) h0⟩

theorem image_mem_tri {e : Fin (d * k + 1) → Cell d k} (he : IsFull (freeS d k) e) :
    univ.image e ∈ tri d k := by
  have := (he.2 (Fin.last _)).1
  rwa [pre_last] at this

theorem zero_notMem {e : Fin (d * k + 1) → Cell d k} (he : IsFull (freeS d k) e) :
    e 0 ∉ DD d k := fun h => singleton_notMem_freeS h (pre_zero e ▸ he.2 0)

theorem card_image {e : Fin (d * k + 1) → Cell d k} (he : Function.Injective e) :
    (univ.image e).card = d * k + 1 := by
  rw [card_image_of_injective _ he, card_univ, Fintype.card_fin]

theorem image_update_last {e : Fin (d * k + 1) → Cell d k} (he : Function.Injective e)
    (x : Cell d k) : univ.image (Function.update e (Fin.last _) x) =
      insert x ((univ.image e).erase (e (Fin.last _))) := by
  ext y
  simp only [mem_image, mem_univ, true_and, mem_insert, mem_erase]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i = Fin.last _
    · subst hi
      exact Or.inl (Function.update_self _ _ _)
    · rw [Function.update_of_ne hi]
      exact Or.inr ⟨fun h => hi (he h), i, rfl⟩
  · rintro (rfl | ⟨hne, i, rfl⟩)
    · exact ⟨Fin.last _, Function.update_self _ _ _⟩
    · have hi : i ≠ Fin.last _ := fun h => hne (h ▸ rfl)
      exact ⟨i, Function.update_of_ne hi _ _⟩

theorem injective_update_last {e : Fin (d * k + 1) → Cell d k} (he : Function.Injective e)
    {x : Cell d k} (hx : x ∉ (univ.image e).erase (e (Fin.last _))) :
    Function.Injective (Function.update e (Fin.last _) x) := by
  have hne : ∀ i, i ≠ Fin.last _ → e i ≠ x := fun i hi h =>
    hx (mem_erase.2 ⟨fun h' => hi (he (h.trans h')), mem_image.2 ⟨i, mem_univ _, h⟩⟩)
  intro a b hab
  by_cases ha : a = Fin.last _ <;> by_cases hb : b = Fin.last _
  · rw [ha, hb]
  · subst ha
    rw [Function.update_self, Function.update_of_ne hb] at hab
    exact absurd hab.symm (hne b hb)
  · subst hb
    rw [Function.update_self, Function.update_of_ne ha] at hab
    exact absurd hab (hne a ha)
  · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
    exact he hab

/-- The image of a full flag with the last entry changed. -/
theorem update_facts {e : Fin (d * k + 1) → Cell d k} (he : IsFull (freeS d k) e) {a : Cell d k}
    (ha : IsFull (freeS d k) (Function.update e (Fin.last _) a)) :
    insert a ((univ.image e).erase (e (Fin.last _))) ∈ tri d k ∧
      a ∉ (univ.image e).erase (e (Fin.last _)) ∧
      (insert a ((univ.image e).erase (e (Fin.last _)))).card = d * k + 1 := by
  have h1 := image_mem_tri ha
  have h2 := card_image ha.1
  rw [image_update_last he.1] at h1 h2
  refine ⟨h1, fun h => ?_, h2⟩
  obtain ⟨i, -, hi⟩ := mem_image.1 (mem_of_mem_erase h)
  have hil : i ≠ Fin.last _ := fun h' => (mem_erase.1 h).1 (h' ▸ hi.symm)
  have := ha.1 (show Function.update e (Fin.last _) a i =
    Function.update e (Fin.last _) a (Fin.last _) by
      rw [Function.update_of_ne hil, Function.update_self, hi])
  exact hil this

/-! ## The measure -/

/-- The number of coordinates where the blocks `s₀` and `s₁` differ. -/
def mis (s0 s1 : Fin k) (t : Cell d k) : ℕ := (univ.filter fun j => t s0 j ≠ t s1 j).card

/-- A coordinate where the blocks `s₀` and `s₁` differ. -/
def jst (s0 s1 : Fin k) (t : Cell d k) : Fin (d + 1) :=
  if h : ∃ j, t s0 j ≠ t s1 j then h.choose else 0

/-- The coordinate `(s₀ or s₁, j)` to be flipped: one not used by the least element `b`. -/
def qst (s0 s1 : Fin k) (b t : Cell d k) : Fin k × Fin (d + 1) :=
  if b s0 (jst s0 s1 t) = .zero then (s0, jst s0 s1 t) else (s1, jst s0 s1 t)

/-- The coordinate to be flipped for a maximal chain. -/
def qc (s0 s1 : Fin k) (c : Finset (Cell d k)) : Fin k × Fin (d + 1) :=
  qst s0 s1 (atR c k) (atR c (k * (d + 1)))

/-- The number of elements of `c` using the coordinate `q`. -/
def cntq (c : Finset (Cell d k)) (q : Fin k × Fin (d + 1)) : ℕ :=
  (c.filter fun x => x q.1 q.2 ≠ .zero).card

/-- The measure of a maximal chain avoiding `D`. -/
def phi (s0 s1 : Fin k) (c : Finset (Cell d k)) : ℕ :=
  (d * k + 1) * mis s0 s1 (atR c (k * (d + 1))) + cntq c (qc s0 s1 c)

/-- The first element of `c` using the coordinate to be flipped. -/
def xst (s0 s1 : Fin k) (c : Finset (Cell d k)) : Cell d k :=
  if h : (c.filter fun x => x (qc s0 s1 c).1 (qc s0 s1 c).2 ≠ .zero).Nonempty then
    (exists_min_image _ rk h).choose else fun _ _ => .zero

/-- The position of `x` in the sequence `e`. -/
def pidx {n : ℕ} (e : Fin (n + 1) → Cell d k) (x : Cell d k) : ℕ :=
  ∑ i, if e i = x then (i : ℕ) else 0

/-- The position of the first element of `D`. -/
def fstD {n : ℕ} (e : Fin (n + 1) → Cell d k) : ℕ :=
  sInf {m | ∃ i : Fin (n + 1), (i : ℕ) = m ∧ e i ∈ DD d k}

/-- **The measure of a full flag**: the position of the first element of `D` if there is one;
otherwise `phi` of the maximal chain, then the distance of `xst` from the last position. -/
def hsp (s0 s1 : Fin k) (e : Fin (d * k + 1) → Cell d k) : ℕ :=
  if ∃ i, e i ∈ DD d k then fstD e else
    (d * k + 1) + (d * k + 2) * phi s0 s1 (univ.image e) +
      (d * k - pidx e (xst s0 s1 (univ.image e)))

theorem pidx_eq {n : ℕ} {e : Fin (n + 1) → Cell d k} (he : Function.Injective e)
    (i : Fin (n + 1)) : pidx e (e i) = i := by
  simp only [pidx, he.eq_iff, sum_ite_eq', mem_univ, ↓reduceIte]

theorem fstD_le {n : ℕ} {e : Fin (n + 1) → Cell d k} {i : Fin (n + 1)} (hi : e i ∈ DD d k) :
    fstD e ≤ i :=
  Nat.sInf_le ⟨i, rfl, hi⟩

theorem hsp_le_of_mem {s0 s1 : Fin k} {e : Fin (d * k + 1) → Cell d k} {i : Fin (d * k + 1)}
    (hi : e i ∈ DD d k) : hsp s0 s1 e ≤ d * k := by
  unfold hsp
  simp only [show ∃ i, e i ∈ DD d k from ⟨i, hi⟩, ↓reduceIte]
  exact (fstD_le hi).trans (Nat.lt_succ_iff.1 i.2)

theorem hsp_of_forall {s0 s1 : Fin k} {e : Fin (d * k + 1) → Cell d k}
    (h : ∀ i, e i ∉ DD d k) : hsp s0 s1 e = (d * k + 1) + (d * k + 2) *
      phi s0 s1 (univ.image e) + (d * k - pidx e (xst s0 s1 (univ.image e))) := by
  have h' : ¬ ∃ i, e i ∈ DD d k := by push Not; exact h
  unfold hsp
  simp only [h', ↓reduceIte]

/-! ## Phase 1: the chain meets `D` -/

theorem image_comp_swap {n : ℕ} (e : Fin (n + 1) → Cell d k) (i j : Fin (n + 1)) :
    univ.image (e ∘ Equiv.swap i j) = univ.image e := by
  ext x
  simp only [mem_image, mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨Equiv.swap i j a, by rw [Equiv.swap_apply_self]⟩

theorem isFull_swap {e : Fin (d * k + 1) → Cell d k} (he : IsFull (freeS d k) e)
    {i : Fin (d * k + 1)} (hi : (i : ℕ) < d * k)
    (h0 : (e ∘ Equiv.swap i (nxt i hi)) 0 ∉ DD d k) :
    IsFull (freeS d k) (e ∘ Equiv.swap i (nxt i hi)) :=
  isFull_of (he.1.comp (Equiv.injective _)) (by rw [image_comp_swap]; exact image_mem_tri he) h0

theorem step_of_mem {s0 s1 : Fin k} (hn : 1 ≤ d * k) {e : Fin (d * k + 1) → Cell d k}
    (he : IsFull (freeS d k) e) (hD : ∃ i, e i ∈ DD d k) :
    {e ⟨1, Nat.succ_lt_succ hn⟩} ∉ freeS d k ∨
      ∃ i : Fin (d * k + 1), ∃ hi : (i : ℕ) < d * k,
        IsFull (freeS d k) (e ∘ Equiv.swap i (nxt i hi)) ∧
        hsp s0 s1 (e ∘ Equiv.swap i (nxt i hi)) < hsp s0 s1 e := by
  obtain ⟨i0, hi0, hi0D⟩ := Nat.sInf_mem (show {m | ∃ i : Fin (d * k + 1), (i : ℕ) = m ∧
    e i ∈ DD d k}.Nonempty from ⟨_, hD.choose, rfl, hD.choose_spec⟩)
  have hfst : hsp s0 s1 e = i0 := by
    unfold hsp
    simp only [hD, ↓reduceIte]
    exact hi0.symm
  have hi00 : (i0 : ℕ) ≠ 0 := fun h => zero_notMem he (by
    have : i0 = 0 := Fin.ext h
    rw [← this]
    exact hi0D)
  by_cases hi01 : (i0 : ℕ) = 1
  · left
    have : (⟨1, Nat.succ_lt_succ hn⟩ : Fin (d * k + 1)) = i0 := Fin.ext hi01.symm
    rw [this]
    exact singleton_notMem_freeS hi0D
  right
  let i : Fin (d * k + 1) := ⟨i0 - 1, by omega⟩
  have hi : (i : ℕ) < d * k := by simp only [i]; omega
  have hnx : nxt i hi = i0 := Fin.ext (by simp only [nxt, i]; omega)
  have hsw0 : Equiv.swap i (nxt i hi) 0 = 0 := by
    refine Equiv.swap_apply_of_ne_of_ne (fun h => ?_) (fun h => ?_)
    · have := congrArg Fin.val h
      simp only [i, Fin.val_zero] at this
      omega
    · rw [hnx] at h
      exact hi00 (congrArg Fin.val h).symm
  have he' : IsFull (freeS d k) (e ∘ Equiv.swap i (nxt i hi)) :=
    isFull_swap he hi (by rw [Function.comp_apply, hsw0]; exact zero_notMem he)
  refine ⟨i, hi, he', ?_⟩
  have hmem : (e ∘ Equiv.swap i (nxt i hi)) i ∈ DD d k := by
    rw [Function.comp_apply, Equiv.swap_apply_left, hnx]
    exact hi0D
  have h1 : hsp s0 s1 (e ∘ Equiv.swap i (nxt i hi)) ≤ i := by
    unfold hsp
    simp only [show ∃ i', (e ∘ Equiv.swap i (nxt i hi)) i' ∈ DD d k from ⟨i, hmem⟩, ↓reduceIte]
    exact fstD_le hmem
  rw [hfst]
  exact lt_of_le_of_lt h1 (by simp only [i]; omega)

/-! ## Phase 2: the chain avoids `D` -/

section Phase2

variable {s0 s1 : Fin k} (hs : s0 ≠ s1) (hd : 1 ≤ d) {c : Finset (Cell d k)}
  (hc : c ∈ tri d k) (hcc : c.card = d * k + 1) (hcD : ∀ x ∈ c, x ∉ DD d k)

include hc hcc in
theorem bot_spec : atR c k ∈ c ∧ rk (atR c k) = k :=
  atR_spec (exists_rk_eq hc hcc le_rfl (by nlinarith))

include hc hcc in
theorem top_spec : atR c (k * (d + 1)) ∈ c ∧ rk (atR c (k * (d + 1))) = k * (d + 1) :=
  atR_spec (exists_rk_eq hc hcc (by nlinarith) le_rfl)

theorem top_ne_zero {t : Cell d k} (ht : rk t = k * (d + 1)) (s : Fin k) (j : Fin (d + 1)) :
    t s j ≠ .zero :=
  mem_nz.1 ((nz_eq_univ ht) ▸ mem_univ (s, j) : (s, j) ∈ nz t)

include hs in
theorem exists_mis {t : Cell d k} (htD : t ∉ DD d k) : ∃ j, t s0 j ≠ t s1 j := by
  by_contra h
  push Not at h
  exact htD ⟨s0, s1, hs, Or.inl (funext h)⟩

theorem jst_spec {t : Cell d k} (h : ∃ j, t s0 j ≠ t s1 j) :
    t s0 (jst s0 s1 t) ≠ t s1 (jst s0 s1 t) := by
  unfold jst
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

include hs in
/-- The least element does not use the coordinate to be flipped. -/
theorem bot_qst_eq_zero {b t : Cell d k} (hb : ∀ s, b s ≠ qbot) (hbr : rk b = k) (hbt : b ≤ t)
    (hbD : b ∉ DD d k) (ht0 : ∀ s j, t s j ≠ .zero)
    (hj : t s0 (jst s0 s1 t) ≠ t s1 (jst s0 s1 t)) :
    b (qst s0 s1 b t).1 (qst s0 s1 b t).2 = .zero := by
  unfold qst
  by_cases h0 : b s0 (jst s0 s1 t) = .zero
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte]
    by_contra h1
    apply hbD
    refine ⟨s0, s1, hs, Or.inr (funext fun j' => ?_)⟩
    rw [Pi.neg_apply]
    by_cases hj' : j' = jst s0 s1 t
    · subst hj'
      rw [← coord_eq_of_le hbt h0, ← coord_eq_of_le hbt h1]
      exact vee_eq_neg (ht0 _ _) (ht0 _ _) hj
    · have e0 : b s0 j' = .zero := by
        by_contra h
        exact hj' (eq_of_rk_eq hb hbr h h0)
      have e1 : b s1 j' = .zero := by
        by_contra h
        exact hj' (eq_of_rk_eq hb hbr h h1)
      rw [e0, e1]
      rfl

theorem qst_fst (b t : Cell d k) : (qst s0 s1 b t).1 = s0 ∨ (qst s0 s1 b t).1 = s1 := by
  unfold qst
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem qst_snd (b t : Cell d k) : (qst s0 s1 b t).2 = jst s0 s1 t := by
  unfold qst
  split_ifs <;> rfl

/-- The data of a maximal chain avoiding `D`. -/
structure Data (s0 s1 : Fin k) (c : Finset (Cell d k)) : Prop where
  bmem : atR c k ∈ c
  brk : rk (atR c k) = k
  tmem : atR c (k * (d + 1)) ∈ c
  trk : rk (atR c (k * (d + 1))) = k * (d + 1)
  hj : atR c (k * (d + 1)) s0 (jst s0 s1 (atR c (k * (d + 1)))) ≠
    atR c (k * (d + 1)) s1 (jst s0 s1 (atR c (k * (d + 1))))
  bq : atR c k (qc s0 s1 c).1 (qc s0 s1 c).2 = .zero
  tq : atR c (k * (d + 1)) (qc s0 s1 c).1 (qc s0 s1 c).2 ≠ .zero
  xmem : xst s0 s1 c ∈ c
  xq : xst s0 s1 c (qc s0 s1 c).1 (qc s0 s1 c).2 ≠ .zero
  xmin : ∀ y ∈ c, y (qc s0 s1 c).1 (qc s0 s1 c).2 ≠ .zero → rk (xst s0 s1 c) ≤ rk y
  xrk : k < rk (xst s0 s1 c)

include hs hc hcc hcD in
theorem data : Data s0 s1 c := by
  obtain ⟨hbm, hbr⟩ := bot_spec hc hcc
  obtain ⟨htm, htr⟩ := top_spec hc hcc
  have hj := jst_spec (exists_mis hs (hcD _ htm))
  have hbt : atR c k ≤ atR c (k * (d + 1)) := le_of_rk_le hc hbm htm (by rw [hbr, htr]; nlinarith)
  have hbq := bot_qst_eq_zero hs (hc.2 _ hbm) hbr hbt (hcD _ hbm) (top_ne_zero htr) hj
  have htq := top_ne_zero htr (qc s0 s1 c).1 (qc s0 s1 c).2
  have hne : (c.filter fun x => x (qc s0 s1 c).1 (qc s0 s1 c).2 ≠ .zero).Nonempty :=
    ⟨_, mem_filter.2 ⟨htm, htq⟩⟩
  have hx := (exists_min_image _ rk hne).choose_spec
  have hxe : xst s0 s1 c = (exists_min_image _ rk hne).choose := by
    unfold xst
    simp only [hne, ↓reduceDIte]
  rw [← hxe] at hx
  obtain ⟨hxm, hxq⟩ := mem_filter.1 hx.1
  refine ⟨hbm, hbr, htm, htr, hj, hbq, htq, hxm, hxq, fun y hy hyq => hx.2 y
    (mem_filter.2 ⟨hy, hyq⟩), ?_⟩
  rcases (k_le_rk (hc.2 _ hxm)).lt_or_eq with h | h
  · exact h
  · exfalso
    have : xst s0 s1 c = atR c k := rk_injOn hc hxm hbm (by rw [hbr]; exact h.symm)
    rw [this] at hxq
    exact hxq hbq


theorem nz_eq_insert {y x : Cell d k} (hyx : y ≤ x) (hr : rk x = rk y + 1)
    {q : Fin k × Fin (d + 1)} (hq : x q.1 q.2 ≠ .zero) (hyq : y q.1 q.2 = .zero) :
    nz x = insert q (nz y) := by
  have hqy : q ∉ nz y := fun h => (mem_nz.1 h) hyq
  refine (eq_of_subset_of_card_le (insert_subset (mem_nz.2 hq) (nz_mono hyx)) ?_).symm
  rw [card_insert_of_notMem hqy]
  unfold rk at hr
  omega

theorem le_of_le_qbot {y x : Cell d k} (hyx : y ≤ x) (hy : ∀ s, y s ≠ qbot) : ∀ s, x s ≠ qbot := by
  intro s hs
  apply hy s
  funext j
  rcases le_iff_coord.1 hyx s j with h | h
  · exact h
  · rw [h, hs]

theorem arith {n P P' A B : ℕ} (hA : A ≤ n) (h : P' + 1 ≤ P) :
    n + 1 + (n + 2) * P' + A < n + 1 + (n + 2) * P + B := by
  nlinarith

theorem cntq_insert_erase {c : Finset (Cell d k)} {x x' : Cell d k} {q : Fin k × Fin (d + 1)}
    (hx : x ∈ c) (hxq : x q.1 q.2 ≠ .zero) (hx'q : x' q.1 q.2 = .zero) :
    cntq (insert x' (c.erase x)) q + 1 = cntq c q := by
  unfold cntq
  rw [filter_insert, filter_erase]
  simp only [hx'q, ne_eq, not_true_eq_false, ↓reduceIte]
  rw [card_erase_of_mem (mem_filter.2 ⟨hx, hxq⟩)]
  exact Nat.sub_add_cancel (card_pos.2 ⟨x, mem_filter.2 ⟨hx, hxq⟩⟩)

include hs hd in
/-- **Phase 2**: a full flag of a maximal chain avoiding `D` has a neighbour of smaller measure. -/
theorem step_of_forall {e : Fin (d * k + 1) → Cell d k}
    (he : IsFull (freeS d k) e) (hD : ∀ i, e i ∉ DD d k) :
    (∃ i : Fin (d * k + 1), ∃ hi : (i : ℕ) < d * k,
      IsFull (freeS d k) (e ∘ Equiv.swap i (nxt i hi)) ∧
        hsp s0 s1 (e ∘ Equiv.swap i (nxt i hi)) < hsp s0 s1 e) ∨
    (∃ x, IsFull (freeS d k) (Function.update e (Fin.last _) x) ∧
      (∀ y, IsFull (freeS d k) (Function.update e (Fin.last _) y) →
        y = e (Fin.last _) ∨ y = x) ∧
      hsp s0 s1 (Function.update e (Fin.last _) x) < hsp s0 s1 e) := by
  generalize hcdef : univ.image e = c
  have hc : c ∈ tri d k := hcdef ▸ image_mem_tri he
  have hcc : c.card = d * k + 1 := hcdef ▸ card_image he.1
  have hcD : ∀ x ∈ c, x ∉ DD d k := by
    intro x hx
    rw [← hcdef] at hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact hD i
  obtain ⟨hbm, hbr, htm, htr, -, -, -, hxm, hxq, hxmin, hxrk⟩ := data hs hc hcc hcD
  have hcpre : ∀ y ∈ c, ∃ i, e i = y := by
    intro y hy
    rw [← hcdef] at hy
    obtain ⟨i, -, hi⟩ := mem_image.1 hy
    exact ⟨i, hi⟩
  obtain ⟨p, hp⟩ := hcpre _ hxm
  have hhs : hsp s0 s1 e = (d * k + 1) + (d * k + 2) * phi s0 s1 c + (d * k - p) := by
    rw [hsp_of_forall hD, hcdef, ← hp, pidx_eq he.1]
  have h0l : (0 : Fin (d * k + 1)) ≠ Fin.last _ := fun h => by
    have := congrArg Fin.val h
    simp at this
    omega
  by_cases hpl : (p : ℕ) < d * k
  · -- move the element to be flipped one position up
    left
    have he' := isFull_swap he hpl (hD _)
    refine ⟨p, hpl, he', ?_⟩
    have hD' : ∀ i, (e ∘ Equiv.swap p (nxt p hpl)) i ∉ DD d k := fun i => hD _
    have h1 : (e ∘ Equiv.swap p (nxt p hpl)) (nxt p hpl) = xst s0 s1 c := by
      rw [Function.comp_apply, Equiv.swap_apply_right, hp]
    rw [hsp_of_forall hD', image_comp_swap, hcdef, hhs, ← h1,
      pidx_eq (he.1.comp (Equiv.injective _))]
    simp only [nxt]
    omega
  right
  have hpL : p = Fin.last _ := Fin.ext (by simp only [Fin.val_last]; have := p.2; omega)
  subst hpL
  generalize hxdef : xst s0 s1 c = x at hp hxm hxq hxmin hxrk
  generalize hqdef : qc s0 s1 c = q at hxq hxmin
  have hr1 := hxrk
  obtain ⟨y, hy, hyr⟩ := exists_rk_eq hc hcc (m := rk x - 1) (by omega)
    (by have := rk_le x; omega)
  have hyx : y ≤ x := le_of_rk_le hc hy hxm (by omega)
  have hyq : y q.1 q.2 = .zero := by
    by_contra h
    have := hxmin y hy h
    omega
  have hyne : y ≠ x := fun h => by rw [h] at hyr; omega
  have hb : ∀ s, y s ≠ qbot := hc.2 y hy
  have hbx : atR c k ≠ x := fun h => by have := hbr; rw [h] at this; omega
  -- the measure after a flip whose new chain avoids `D`
  have hmeas : ∀ x', IsFull (freeS d k) (Function.update e (Fin.last _) x') →
      phi s0 s1 (insert x' (c.erase x)) + 1 ≤ phi s0 s1 c →
      hsp s0 s1 (Function.update e (Fin.last _) x') < hsp s0 s1 e := by
    intro x' he' hphi
    by_cases hD' : ∃ i, Function.update e (Fin.last _) x' i ∈ DD d k
    · obtain ⟨i, hi⟩ := hD'
      have := hsp_le_of_mem (s0 := s0) (s1 := s1) hi
      rw [hhs]
      omega
    · push Not at hD'
      rw [hsp_of_forall hD', image_update_last he.1, hcdef, hp, hhs]
      exact arith (Nat.sub_le _ _) hphi
  by_cases hrt : rk x < k * (d + 1)
  · -- flip in the middle: `x` becomes `z` without the coordinate `q`
    obtain ⟨z, hz, hzr⟩ := exists_rk_eq hc hcc (m := rk x + 1) (by omega) (by omega)
    have hxz : x ≤ z := le_of_rk_le hc hxm hz (by omega)
    have hzq : z q.1 q.2 ≠ .zero := by rw [coord_eq_of_le hxz hxq]; exact hxq
    have hzne : z ≠ x := fun h => by rw [h] at hzr; omega
    let x' : Cell d k := fun s j => if (s, j) = q then .zero else z s j
    have hx'q : x' q.1 q.2 = .zero := by simp [x']
    have hx'z : x' ≤ z := le_iff_coord.2 fun s j => by
      simp only [x']
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hyx' : y ≤ x' := le_iff_coord.2 fun s j => by
      simp only [x']
      split_ifs with h
      · left
        have h' := hyq
        rw [← h] at h'
        exact h'
      · exact le_iff_coord.1 (hyx.trans hxz) s j
    have hnzx' : nz x' = (nz z).erase q := by
      ext q'
      simp only [mem_nz, mem_erase, x']
      constructor
      · intro h
        split_ifs at h with h'
        · exact absurd rfl h
        · exact ⟨fun h'' => h' (by rw [h'']), h⟩
      · rintro ⟨h1, h2⟩
        have h3 : (q'.1, q'.2) ≠ q := by rw [Prod.mk.eta]; exact h1
        simp only [h3, ↓reduceIte]
        exact h2
    have hrx' : rk x' = rk x := by
      rw [rk, hnzx', card_erase_of_mem (mem_nz.2 hzq)]
      have : (nz z).card = rk x + 1 := hzr
      omega
    have hnzx : nz x = insert q (nz y) := nz_eq_insert hyx (by omega) hxq hyq
    have hcomp : ∀ w ∈ c, w ≠ x → w ≤ x' ∨ x' ≤ w := by
      intro w hw hwx
      rcases lt_or_gt_of_ne (fun h : rk w = rk x => hwx (rk_injOn hc hw hxm h)) with h | h
      · exact Or.inl ((le_of_rk_le hc hw hy (by omega)).trans hyx')
      · exact Or.inr (hx'z.trans (le_of_rk_le hc hz hw (by omega)))
    have hnot : x' ∉ c.erase x := fun h =>
      (mem_erase.1 h).1 (rk_injOn hc (mem_of_mem_erase h) hxm hrx')
    have htri := insert_erase_mem_tri hc (le_of_le_qbot hyx' hb) hcomp
    have he' : IsFull (freeS d k) (Function.update e (Fin.last _) x') := by
      refine isFull_of (injective_update_last he.1 (by rw [hcdef, hp]; exact hnot))
        (by rw [image_update_last he.1, hcdef, hp]; exact htri) ?_
      rw [Function.update_of_ne h0l]
      exact hD 0
    refine ⟨x', he', fun a ha => ?_, hmeas x' he' ?_⟩
    · -- the only possible last entries are `x` and `x'`
      obtain ⟨ht, hanot, hcard⟩ := update_facts he ha
      rw [hcdef, hp] at ht hanot hcard
      have hra : rk a = rk x := by
        obtain ⟨w, hw, hwr⟩ := exists_rk_eq ht hcard (m := rk x) (by omega) (by omega)
        rcases mem_insert.1 hw with rfl | hw
        · exact hwr
        · exact absurd (rk_injOn hc (mem_of_mem_erase hw) hxm hwr) (mem_erase.1 hw).1
      have hya : y ≤ a := le_of_rk_le ht (mem_insert_of_mem (mem_erase.2 ⟨hyne, hy⟩))
        (mem_insert_self _ _) (by omega)
      have haz : a ≤ z := le_of_rk_le ht (mem_insert_self _ _)
        (mem_insert_of_mem (mem_erase.2 ⟨hzne, hz⟩)) (by omega)
      rw [hp]
      by_cases haq : a q.1 q.2 = .zero
      · right
        refine eq_of_le_of_nz haz hx'z (eq_of_subset_of_card_le (fun q' hq' => ?_) ?_)
        · rw [hnzx']
          refine mem_erase.2 ⟨fun h => (mem_nz.1 hq') (h ▸ haq), nz_mono haz hq'⟩
        · rw [← rk, ← rk, hra, hrx']
      · left
        refine eq_of_le_of_nz haz hxz (eq_of_subset_of_card_le ?_ ?_).symm
        · rw [hnzx]
          exact insert_subset (mem_nz.2 haq) (nz_mono hya)
        · rw [← rk, ← rk, hra]
    · -- `phi` decreases by one
      have hbm : atR c k ∈ insert x' (c.erase x) := mem_insert_of_mem (mem_erase.2 ⟨hbx, hbm⟩)
      have htx : atR c (k * (d + 1)) ≠ x := fun h => by
        have := htr
        rw [h] at this
        omega
      have htm : atR c (k * (d + 1)) ∈ insert x' (c.erase x) :=
        mem_insert_of_mem (mem_erase.2 ⟨htx, htm⟩)
      have hcard' : (insert x' (c.erase x)).card = d * k + 1 := by
        rw [card_insert_of_notMem hnot, card_erase_of_mem hxm, hcc]
        rfl
      have h1 : atR (insert x' (c.erase x)) k = atR c k := by
        have := atR_eq htri hbm
        rwa [hbr] at this
      have h2 : atR (insert x' (c.erase x)) (k * (d + 1)) = atR c (k * (d + 1)) := by
        have := atR_eq htri htm
        rwa [htr] at this
      have hq' : qc s0 s1 (insert x' (c.erase x)) = q := by
        rw [← hqdef]
        unfold qc
        rw [h1, h2]
      unfold phi
      rw [h2, hq', hqdef, ← cntq_insert_erase hxm hxq hx'q]
      omega
  · -- flip at the top: `x` is the largest element, change the sign of `q`
    have hrx : rk x = k * (d + 1) := le_antisymm (rk_le x) (not_lt.1 hrt)
    have hx0 : ∀ s j, x s j ≠ .zero := top_ne_zero hrx
    have hxt : atR c (k * (d + 1)) = x := by
      have := atR_eq hc hxm
      rwa [hrx] at this
    let x' : Cell d k := fun s j => if (s, j) = q then -(x s j) else x s j
    have hx'0 : ∀ s j, x' s j ≠ .zero := by
      intro s j
      simp only [x']
      split_ifs
      · exact vee_neg_ne_zero (hx0 s j)
      · exact hx0 s j
    have hyx' : y ≤ x' := le_iff_coord.2 fun s j => by
      simp only [x']
      split_ifs with h
      · left
        have h' := hyq
        rw [← h] at h'
        exact h'
      · exact le_iff_coord.1 hyx s j
    have hrx' : rk x' = k * (d + 1) := by
      have : nz x' = univ := eq_univ_of_forall fun q' => mem_nz.2 (hx'0 _ _)
      rw [rk, this]
      simp
    have hcomp : ∀ w ∈ c, w ≠ x → w ≤ x' ∨ x' ≤ w := by
      intro w hw hwx
      left
      have : rk w < rk x :=
        lt_of_le_of_ne (hrx ▸ rk_le w) (fun h => hwx (rk_injOn hc hw hxm h))
      exact (le_of_rk_le hc hw hy (by omega)).trans hyx'
    have hnot : x' ∉ c.erase x := fun h =>
      (mem_erase.1 h).1 (rk_injOn hc (mem_of_mem_erase h) hxm (by rw [hrx', hrx]))
    have htri := insert_erase_mem_tri hc (le_of_le_qbot hyx' hb) hcomp
    have he' : IsFull (freeS d k) (Function.update e (Fin.last _) x') := by
      refine isFull_of (injective_update_last he.1 (by rw [hcdef, hp]; exact hnot))
        (by rw [image_update_last he.1, hcdef, hp]; exact htri) ?_
      rw [Function.update_of_ne h0l]
      exact hD 0
    have hy0 : ∀ s j, (s, j) ≠ q → y s j ≠ .zero := by
      have hnzx := nz_eq_insert hyx (by omega) hxq hyq
      intro s j hsj hyz
      have : (s, j) ∈ nz x := mem_nz.2 (hx0 s j)
      rw [hnzx] at this
      rcases mem_insert.1 this with h | h
      · exact hsj h
      · exact (mem_nz.1 h) hyz
    refine ⟨x', he', fun a ha => ?_, hmeas x' he' ?_⟩
    · -- the only possible last entries are `x` and `x'`
      obtain ⟨ht, hanot, hcard⟩ := update_facts he ha
      rw [hcdef, hp] at ht hanot hcard
      have hra : rk a = rk x := by
        obtain ⟨w, hw, hwr⟩ := exists_rk_eq ht hcard (m := rk x) (by omega) (by omega)
        rcases mem_insert.1 hw with rfl | hw
        · exact hwr
        · exact absurd (rk_injOn hc (mem_of_mem_erase hw) hxm hwr) (mem_erase.1 hw).1
      have hya : y ≤ a := le_of_rk_le ht (mem_insert_of_mem (mem_erase.2 ⟨hyne, hy⟩))
        (mem_insert_self _ _) (by omega)
      have ha0 := top_ne_zero (hra.trans hrx)
      rw [hp]
      have hcoord : ∀ s j, (s, j) ≠ q → a s j = x s j := fun s j h => by
        rw [coord_eq_of_le hya (hy0 s j h), coord_eq_of_le hyx (hy0 s j h)]
      by_cases haq : a q.1 q.2 = x q.1 q.2
      · left
        funext s j
        by_cases h : (s, j) = q
        · have h1 : s = q.1 := congrArg Prod.fst h
          have h2 : j = q.2 := congrArg Prod.snd h
          subst h1 h2
          exact haq
        · exact hcoord s j h
      · right
        funext s j
        simp only [x']
        split_ifs with h
        · have h1 : s = q.1 := congrArg Prod.fst h
          have h2 : j = q.2 := congrArg Prod.snd h
          subst h1 h2
          exact vee_eq_neg (ha0 _ _) (hx0 _ _) haq
        · exact hcoord s j h
    · -- `phi` decreases: one mismatch fewer
      have hbm' : atR c k ∈ insert x' (c.erase x) := mem_insert_of_mem (mem_erase.2 ⟨hbx, hbm⟩)
      have hcard' : (insert x' (c.erase x)).card = d * k + 1 := by
        rw [card_insert_of_notMem hnot, card_erase_of_mem hxm, hcc]
        rfl
      have h2 : atR (insert x' (c.erase x)) (k * (d + 1)) = x' := by
        have := atR_eq htri (mem_insert_self x' _)
        rwa [hrx'] at this
      have hj : q.2 = jst s0 s1 x ∧ (q.1 = s0 ∨ q.1 = s1) := by
        rw [← hqdef]
        unfold qc
        rw [hxt]
        exact ⟨qst_snd _ _, qst_fst _ _⟩
      have hjx : x s0 (jst s0 s1 x) ≠ x s1 (jst s0 s1 x) := jst_spec (exists_mis hs (hcD _ hxm))
      have hmis : mis s0 s1 x' + 1 = mis s0 s1 x := by
        unfold mis
        have hfil : (univ.filter fun j => x' s0 j ≠ x' s1 j) =
            (univ.filter fun j => x s0 j ≠ x s1 j).erase (jst s0 s1 x) := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_erase]
          by_cases hj' : j = jst s0 s1 x
          · subst hj'
            have hneg := vee_eq_neg (hx0 _ _) (hx0 _ _) hjx
            have hq : q = (q.1, jst s0 s1 x) := Prod.ext rfl hj.1
            simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_not, x']
            rcases hj.2 with h | h
            · have e0 : (s0, jst s0 s1 x) = q := by rw [hq, h]
              have e1 : (s1, jst s0 s1 x) ≠ q := by
                rw [hq, h]
                intro h'
                exact hs (congrArg Prod.fst h').symm
              simp only [e0, e1, ↓reduceIte, hneg, neg_neg]
            · have e0 : (s0, jst s0 s1 x) ≠ q := by
                rw [hq, h]
                intro h'
                exact hs (congrArg Prod.fst h')
              have e1 : (s1, jst s0 s1 x) = q := by rw [hq, h]
              simp only [e0, e1, ↓reduceIte, hneg]
          · have h0 : (s0, j) ≠ q := fun h => hj' (by rw [← hj.1, ← h])
            have h1 : (s1, j) ≠ q := fun h => hj' (by rw [← hj.1, ← h])
            simp only [x', h0, h1, ↓reduceIte, hj', not_false_eq_true, true_and, ne_eq]
        have hmem : jst s0 s1 x ∈ univ.filter fun j => x s0 j ≠ x s1 j := by simp [hjx]
        rw [hfil, card_erase_of_mem hmem]
        exact Nat.sub_add_cancel (card_pos.2 ⟨_, hmem⟩)
      have hcnt : 1 ≤ cntq c q := card_pos.2 ⟨x, mem_filter.2 ⟨hxm, hxq⟩⟩
      have hcnt' : cntq (insert x' (c.erase x)) (qc s0 s1 (insert x' (c.erase x))) ≤
          d * k + 1 := (card_filter_le _ _).trans hcard'.le
      unfold phi
      rw [h2, hxt, hqdef, ← hmis]
      nlinarith

end Phase2

theorem card_le_of_tri {σ : Finset (Cell d k)} (hσ : σ ∈ tri d k) : σ.card ≤ d * k + 1 := by
  have hinj : Set.InjOn rk (σ : Set (Cell d k)) := fun x hx y hy h => rk_injOn hσ hx hy h
  rw [← card_image_of_injOn hinj]
  refine (card_le_card (s := σ.image rk) (t := Icc k (k * (d + 1))) fun m hm => ?_).trans ?_
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hm
    exact mem_Icc.2 ⟨k_le_rk (hσ.2 x hx), rk_le x⟩
  · rw [Nat.card_Icc, Nat.mul_succ, Nat.mul_comm d k]
    omega

end Spine

open Spine

/-- **A codimension-one `W_k`-spine of `Z_{d,k}`.** For `d ≥ 1` and `k ≥ 2`, the order complex
`N = Δ(T ∖ L)` retracts `W_k`-equivariantly onto an invariant subcomplex `X` whose faces have at
most `dk` vertices: a continuous `W_k`-map `r` sends `|N|` into `|X|` and fixes `|X|`. -/
theorem exists_spine (hd : 1 ≤ d) (hk : 2 ≤ k) :
    Retracts (Wk k) (chainCx (freeS d k)) (d * k) := by
  have : NeZero k := ⟨by omega⟩
  have hn : 1 ≤ d * k := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  let s0 : Fin k := ⟨0, by omega⟩
  let s1 : Fin k := ⟨1, by omega⟩
  have hs : s0 ≠ s1 := fun h => by simpa [s0, s1] using congrArg Fin.val h
  have hS : ∀ σ ∈ freeS d k, σ.Nonempty ∧ σ.card ≤ d * k + 1 :=
    fun σ hσ => ⟨hσ.1.1.1, card_le_of_tri hσ.1⟩
  refine exists_retraction_flags (S := freeS d k) (hS := hS) (hn := hn)
    (hinv := fun g σ hσ => smul_mem_freeS hσ g) (hfree := fun g σ hσ hg => eq_one_of_smul_eq hσ hg)
    (hs := hsp s0 s1) (hstep := fun e he => ?_)
  by_cases hD : ∃ i, e i ∈ DD d k
  · rcases step_of_mem hn he hD with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · push Not at hD
    exact Or.inr (step_of_forall hs hd he hD)

end TopComb.MassPartition
