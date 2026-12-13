module

public import TopComb.Simplicial.Homology.SetChains
public import Mathlib.Order.Sum.Order
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
# Joins of set-indexed chains: the reduction steps behind Lemma 21 of arXiv:2210.11316

Chains are the set-indexed chains of `TopComb.SetChain` on a finite linearly ordered vertex type.
For the vertex type `α ⊕ₗ α` (all "plus" vertices `ip a` before all "minus" vertices `im b`) a set
of vertices is a join `jf P M` of a plus part `P` and a minus part `M`.

* `bd_apply`: the pointwise boundary formula `(∂c)(t) = ∑_{v ∉ t} ± c(t ∪ {v})`;
* `bd_jf`: its form on joins, the chain-level formula `∂(τ * c) = ∂τ * c ± τ * ∂c`;
* `Acyc R S j`: every cycle of `S` with `j` vertices bounds (`HZero R S k = Acyc R S (k + 1)`;
  `Acyc R S 0` says that `S` has a vertex);
* `reduce_plus_iter`, `reduce_minus_iter`: if the links `{M | jf P M ∈ S}` (resp.
  `{P | jf P M ∈ S}`) of all large plus (resp. minus) parts are acyclic in the right degree, every
  cycle of `S` is homologous in `S` to a cycle all of whose faces have small plus (resp. minus)
  part. This is the gluing step (Lemma 21) of arXiv:2210.11316 in deterministic form;
* `acyc_union`: a chain-level Mayer–Vietoris step;
* `acyc_one_of_reach`: the reduced `H̃₀` vanishes when the graph of the edges is connected.
-/

noncomputable section

open Finset Finsupp

namespace TopComb.SetChain

/-! ### The pointwise boundary formula -/

section Pointwise

variable {β : Type*} [LinearOrder β] [Fintype β] (R : Type*) [CommRing R]

/-- The pointwise boundary formula: `(∂ c)(t) = ∑_{v ∉ t} sgn (t ∪ {v}) v · c (t ∪ {v})`. -/
theorem bd_apply (c : Finset β →₀ R) (t : Finset β) :
    bd R c t = ∑ v ∈ univ \ t, sgn R (insert v t) v * c (insert v t) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, Finsupp.add_apply, ha, hb, mul_add, Finset.sum_add_distrib]
  | single s r =>
    rw [bd_single, Finsupp.smul_apply, bdFace_apply, smul_eq_mul, Finset.mul_sum]
    simp only [Finsupp.single_apply]
    have hfil : (univ \ t).filter (fun v => s = insert v t) = s.filter (fun v => s.erase v = t) := by
      ext v
      simp only [mem_filter, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro ⟨hv, rfl⟩
        exact ⟨mem_insert_self _ _, erase_insert hv⟩
      · rintro ⟨hv, rfl⟩
        exact ⟨notMem_erase _ _, (insert_erase hv).symm⟩
    have e1 : ∑ v ∈ s, r * (if s.erase v = t then sgn R s v else 0) =
        ∑ v ∈ s.filter (fun v => s.erase v = t), r * sgn R s v := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    have e2 : ∑ v ∈ univ \ t, sgn R (insert v t) v * (if s = insert v t then r else 0) =
        ∑ v ∈ (univ \ t).filter (fun v => s = insert v t), sgn R (insert v t) v * r := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    rw [e1, e2, hfil]
    refine Finset.sum_congr rfl fun v hv => ?_
    have : insert v t = s := by
      obtain ⟨hvs, rfl⟩ := (mem_filter.1 hv)
      exact insert_erase hvs
    rw [this, mul_comm]

end Pointwise

/-! ### Joins of faces -/

section Vertices

variable {α : Type*}

/-- The plus copy of a vertex. -/
def ip (a : α) : α ⊕ₗ α := toLex (Sum.inl a)

/-- The minus copy of a vertex. -/
def im (b : α) : α ⊕ₗ α := toLex (Sum.inr b)

theorem ip_injective : Function.Injective (ip : α → α ⊕ₗ α) := fun _ _ h =>
  Sum.inl_injective (toLex.injective h)

theorem im_injective : Function.Injective (im : α → α ⊕ₗ α) := fun _ _ h =>
  Sum.inr_injective (toLex.injective h)

theorem ip_ne_im (a b : α) : ip a ≠ im b := fun h => Sum.inl_ne_inr (toLex.injective h)

theorem im_ne_ip (a b : α) : im b ≠ ip a := (ip_ne_im a b).symm

variable [LinearOrder α]

theorem ip_lt_im (a b : α) : ip a < im b := Sum.Lex.inl_lt_inr a b

theorem ip_lt_ip {a a' : α} : ip a < ip a' ↔ a < a' := Sum.Lex.inl_lt_inl_iff

theorem im_lt_im {b b' : α} : im b < im b' ↔ b < b' := Sum.Lex.inr_lt_inr_iff

theorem not_im_lt_ip (a b : α) : ¬ im b < ip a := Sum.Lex.not_inr_lt_inl

omit [LinearOrder α] in
theorem lex_cases (x : α ⊕ₗ α) : (∃ a, x = ip a) ∨ ∃ b, x = im b := by
  rcases h : ofLex x with a | b
  · exact Or.inl ⟨a, by rw [ip, ← h, toLex_ofLex]⟩
  · exact Or.inr ⟨b, by rw [im, ← h, toLex_ofLex]⟩

end Vertices

variable {α : Type*} [LinearOrder α] [Fintype α]

/-- `ip` as an embedding. -/
def ipE : α ↪ α ⊕ₗ α := ⟨ip, ip_injective⟩

/-- `im` as an embedding. -/
def imE : α ↪ α ⊕ₗ α := ⟨im, im_injective⟩

/-- The join of a plus part `P` and a minus part `M`. -/
def jf (P M : Finset α) : Finset (α ⊕ₗ α) := P.map ipE ∪ M.map imE

/-- The plus part of a set of signed vertices. -/
def pl (s : Finset (α ⊕ₗ α)) : Finset α := univ.filter fun a => ip a ∈ s

/-- The minus part of a set of signed vertices. -/
def mi (s : Finset (α ⊕ₗ α)) : Finset α := univ.filter fun b => im b ∈ s

omit [Fintype α] in
@[simp] theorem ip_mem_jf {P M : Finset α} {a : α} : ip a ∈ jf P M ↔ a ∈ P := by
  simp only [jf, mem_union, mem_map]
  constructor
  · rintro (⟨x, hx, h⟩ | ⟨x, _, h⟩)
    · exact ip_injective h ▸ hx
    · exact absurd h (im_ne_ip _ _)
  · exact fun h => Or.inl ⟨a, h, rfl⟩

omit [Fintype α] in
@[simp] theorem im_mem_jf {P M : Finset α} {b : α} : im b ∈ jf P M ↔ b ∈ M := by
  simp only [jf, mem_union, mem_map]
  constructor
  · rintro (⟨x, _, h⟩ | ⟨x, hx, h⟩)
    · exact absurd h (ip_ne_im _ _)
    · exact im_injective h ▸ hx
  · exact fun h => Or.inr ⟨b, h, rfl⟩

@[simp] theorem mem_pl {s : Finset (α ⊕ₗ α)} {a : α} : a ∈ pl s ↔ ip a ∈ s := by simp [pl]

@[simp] theorem mem_mi {s : Finset (α ⊕ₗ α)} {b : α} : b ∈ mi s ↔ im b ∈ s := by simp [mi]

@[simp] theorem pl_jf (P M : Finset α) : pl (jf P M) = P := by ext; simp

@[simp] theorem mi_jf (P M : Finset α) : mi (jf P M) = M := by ext; simp

theorem jf_pl_mi (s : Finset (α ⊕ₗ α)) : jf (pl s) (mi s) = s := by
  ext x
  rcases lex_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> simp

theorem jf_inj {P M P' M' : Finset α} (h : jf P M = jf P' M') : P = P' ∧ M = M' :=
  ⟨by rw [← pl_jf P M, h, pl_jf], by rw [← mi_jf P M, h, mi_jf]⟩

omit [Fintype α] in
theorem card_jf (P M : Finset α) : (jf P M).card = P.card + M.card := by
  rw [jf, card_union_of_disjoint, card_map, card_map]
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨a, _, rfl⟩ := mem_map.1 hx
  obtain ⟨b, _, h⟩ := mem_map.1 hx'
  exact ip_ne_im a b h.symm

theorem card_eq (s : Finset (α ⊕ₗ α)) : s.card = (pl s).card + (mi s).card := by
  conv_lhs => rw [← jf_pl_mi s]
  exact card_jf _ _

omit [Fintype α] in
theorem jf_subset_jf {P M P' M' : Finset α} (hP : P ⊆ P') (hM : M ⊆ M') :
    jf P M ⊆ jf P' M' := union_subset_union (map_subset_map.2 hP) (map_subset_map.2 hM)

omit [Fintype α] in
theorem insert_ip_jf [DecidableEq (α ⊕ₗ α)] (a : α) (P M : Finset α) : insert (ip a) (jf P M) = jf (insert a P) M := by
  ext x
  rcases lex_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · simp [ip_injective.eq_iff]
  · simp [im_ne_ip]

omit [Fintype α] in
theorem insert_im_jf [DecidableEq (α ⊕ₗ α)] (b : α) (P M : Finset α) : insert (im b) (jf P M) = jf P (insert b M) := by
  ext x
  rcases lex_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · simp [ip_ne_im]
  · simp [im_injective.eq_iff]

omit [Fintype α] in
theorem pos_jf_ip (P M : Finset α) (a : α) : pos (jf P M) (ip a) = pos P a := by
  unfold pos
  have : (jf P M).filter (· < ip a) = (P.filter (· < a)).map ipE := by
    ext x
    rcases lex_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · simp only [mem_filter, ip_mem_jf, ip_lt_ip, mem_map]
      constructor
      · exact fun h => ⟨c, h, rfl⟩
      · rintro ⟨y, hy, h⟩
        rw [show ipE y = ip y from rfl, ip_injective.eq_iff] at h
        subst h; exact hy
    · simp only [mem_filter, im_mem_jf, mem_map]
      constructor
      · rintro ⟨_, h⟩; exact absurd h (not_im_lt_ip _ _)
      · rintro ⟨y, _, h⟩; exact absurd h (ip_ne_im _ _)
  rw [this, card_map]

omit [Fintype α] in
theorem pos_jf_im (P M : Finset α) (b : α) : pos (jf P M) (im b) = P.card + pos M b := by
  unfold pos
  have : (jf P M).filter (· < im b) = jf P (M.filter (· < b)) := by
    ext x
    rcases lex_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · simp [ip_lt_im]
    · simp [im_lt_im]
  rw [this, card_jf]

variable (R : Type*) [CommRing R]

omit [Fintype α] in
theorem sgn_jf_ip (P M : Finset α) (a : α) : sgn R (jf P M) (ip a) = sgn R P a := by
  rw [sgn, sgn, pos_jf_ip]

omit [Fintype α] in
theorem sgn_jf_im (P M : Finset α) (b : α) :
    sgn R (jf P M) (im b) = (-1) ^ P.card * sgn R M b := by
  rw [sgn, sgn, pos_jf_im, pow_add]

/-- Sums over the vertices outside a join split into the plus and the minus vertices. -/
theorem sum_compl_jf [DecidableEq (α ⊕ₗ α)] {M' : Type*} [AddCommMonoid M'] (P M : Finset α) (f : α ⊕ₗ α → M') :
    ∑ x ∈ univ \ jf P M, f x = ∑ a ∈ univ \ P, f (ip a) + ∑ b ∈ univ \ M, f (im b) := by
  have hdisj : Disjoint ((univ \ P).map ipE) ((univ \ M).map imE) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨a, _, rfl⟩ := mem_map.1 hx
    obtain ⟨b, _, h⟩ := mem_map.1 hx'
    exact ip_ne_im a b h.symm
  have : univ \ jf P M = ((univ \ P).map ipE).disjUnion ((univ \ M).map imE) hdisj := by
    ext x
    rcases lex_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · simp only [mem_sdiff, mem_univ, ip_mem_jf, true_and, disjUnion_eq_union, mem_union,
        mem_map]
      constructor
      · exact fun h => Or.inl ⟨c, by simpa using h, rfl⟩
      · rintro (⟨y, hy, h⟩ | ⟨y, _, h⟩)
        · rw [show ipE y = ip y from rfl, ip_injective.eq_iff] at h
          subst h; simpa using hy
        · exact absurd h (im_ne_ip _ _)
    · simp only [mem_sdiff, mem_univ, im_mem_jf, true_and, disjUnion_eq_union, mem_union,
        mem_map]
      constructor
      · exact fun h => Or.inr ⟨c, by simpa using h, rfl⟩
      · rintro (⟨y, _, h⟩ | ⟨y, hy, h⟩)
        · exact absurd h (ip_ne_im _ _)
        · rw [show imE y = im y from rfl, im_injective.eq_iff] at h
          subst h; simpa using hy
  rw [this, sum_disjUnion, sum_map, sum_map]
  rfl

/-- **The boundary on joins.** For a chain `c` on `α ⊕ₗ α`,
`(∂ c)(P * M) = ∑_{a ∉ P} ± c((P ∪ {a}) * M) + (-1)^{|P|} ∑_{b ∉ M} ± c(P * (M ∪ {b}))`; this is
the formula `∂(τ * c) = ∂τ * c + (-1)^{|τ|} τ * ∂c` read off coefficientwise. -/
theorem bd_jf (c : Finset (α ⊕ₗ α) →₀ R) (P M : Finset α) :
    bd R c (jf P M) = ∑ a ∈ univ \ P, sgn R (insert a P) a * c (jf (insert a P) M) +
      (-1) ^ P.card * ∑ b ∈ univ \ M, sgn R (insert b M) b * c (jf P (insert b M)) := by
  rw [bd_apply, sum_compl_jf, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [insert_ip_jf, sgn_jf_ip]
  · refine Finset.sum_congr rfl fun b hb => ?_
    rw [insert_im_jf, sgn_jf_im, mul_assoc]

/-! ### Acyclicity -/

/-- Every cycle of `S` with `j` vertices is the boundary of a chain of `S` with `j + 1`
vertices. `HZero R S k` is `Acyc R S (k + 1)`; `Acyc R S 0` holds iff `S` has a vertex (for
`R ≠ 0`). -/
def Acyc {β : Type*} [LinearOrder β] (S : Set (Finset β)) (j : ℕ) : Prop :=
  ∀ z, supp R S j z → bd R z = 0 → ∃ y, supp R S (j + 1) y ∧ bd R y = z

theorem hZero_iff_acyc {β : Type*} [LinearOrder β] (S : Set (Finset β)) (k : ℕ) :
    HZero R S k ↔ Acyc R S (k + 1) := Iff.rfl

/-- A complex with a vertex has no reduced homology in degree `-1`. -/
theorem acyc_zero {β : Type*} [LinearOrder β] {S : Set (Finset β)} {w : β} (hw : {w} ∈ S) :
    Acyc R S 0 := by
  classical
  intro z hz _
  refine ⟨single {w} (z ∅), ?_, ?_⟩
  · rw [supp_iff]
    intro s hs
    rw [single_apply] at hs
    split_ifs at hs with h
    · exact ⟨h ▸ hw, by rw [← h, card_singleton]⟩
    · exact absurd rfl hs
  · rw [bd_single, bdFace, sum_singleton, erase_singleton]
    have hsgn : sgn R ({w} : Finset β) w = 1 := by simp [sgn, pos, Finset.filter_singleton]
    rw [hsgn, one_smul]
    ext s
    rw [Finsupp.smul_apply, single_apply, smul_eq_mul]
    by_cases hs : s = ∅
    · subst hs; simp
    · rw [ite_eq_right (Ne.symm hs), mul_zero]
      by_contra hne
      have := ((supp_iff R).1 hz s (Ne.symm hne)).2
      exact hs (card_eq_zero.1 this)

theorem supp_zero {β : Type*} [LinearOrder β] (S : Set (Finset β)) (n : ℕ) :
    supp R S n (0 : Finset β →₀ R) := Submodule.zero_mem _

theorem supp_add {β : Type*} [LinearOrder β] {S : Set (Finset β)} {n : ℕ}
    {c c' : Finset β →₀ R} (hc : supp R S n c) (hc' : supp R S n c') : supp R S n (c + c') :=
  Submodule.add_mem _ hc hc'

theorem supp_sub {β : Type*} [LinearOrder β] {S : Set (Finset β)} {n : ℕ}
    {c c' : Finset β →₀ R} (hc : supp R S n c) (hc' : supp R S n c') : supp R S n (c - c') :=
  Submodule.sub_mem _ hc hc'

theorem supp_mono {β : Type*} [LinearOrder β] {S T : Set (Finset β)} (hST : S ⊆ T) {n : ℕ}
    {c : Finset β →₀ R} (hc : supp R S n c) : supp R T n c := by
  rw [supp_iff] at hc ⊢
  exact fun s hs => ⟨hST (hc s hs).1, (hc s hs).2⟩

/-! ### The reduction steps -/

/-- The faces `M` with `P * M ∈ S`: the link of the plus part `P` on the minus side. -/
def linkM (S : Set (Finset (α ⊕ₗ α))) (P : Finset α) : Set (Finset α) := {M | jf P M ∈ S}

/-- The faces `P` with `P * M ∈ S`: the link of the minus part `M` on the plus side. -/
def linkP (S : Set (Finset (α ⊕ₗ α))) (M : Finset α) : Set (Finset α) := {P | jf P M ∈ S}

/-- `z` is a chain of `S` with `N` vertices whose faces have plus parts of size at most `a` and
minus parts of size at most `b`. -/
def Bnd (S : Set (Finset (α ⊕ₗ α))) (N a b : ℕ) (z : Finset (α ⊕ₗ α) →₀ R) : Prop :=
  ∀ s, z s ≠ 0 → s ∈ S ∧ s.card = N ∧ (pl s).card ≤ a ∧ (mi s).card ≤ b

theorem Bnd.mono {S : Set (Finset (α ⊕ₗ α))} {N a b a' b' : ℕ} {z : Finset (α ⊕ₗ α) →₀ R}
    (h : Bnd R S N a b z) (ha : a ≤ a') (hb : b ≤ b') : Bnd R S N a' b' z := fun s hs =>
  ⟨(h s hs).1, (h s hs).2.1, (h s hs).2.2.1.trans ha, (h s hs).2.2.2.trans hb⟩

theorem Bnd.supp {S : Set (Finset (α ⊕ₗ α))} {N a b : ℕ} {z : Finset (α ⊕ₗ α) →₀ R}
    (h : Bnd R S N a b z) : supp R S N z :=
  (supp_iff R).2 fun s hs => ⟨(h s hs).1, (h s hs).2.1⟩

theorem bnd_of_supp {S : Set (Finset (α ⊕ₗ α))} {N : ℕ} {z : Finset (α ⊕ₗ α) →₀ R}
    (h : supp R S N z) : Bnd R S N N N z := by
  intro s hs
  obtain ⟨h1, h2⟩ := (supp_iff R).1 h s hs
  refine ⟨h1, h2, ?_, ?_⟩ <;> · have := card_eq s; omega

variable {R}

/-- **Reduction of the plus parts** (one step of Lemma 21). Let `S` be closed under subsets,
`z` a cycle of `S` with `N` vertices whose plus parts have at most `t ≥ 1` vertices, and suppose
that for every plus part `P` with `t` vertices the link `linkM S P` has no reduced homology in
degree `N - t - 1`. Then `z` is homologous in `S` to a cycle whose plus parts have at most `t - 1`
vertices; the new faces have minus parts with `N - t + 1` vertices. -/
theorem reduce_plus {S : Set (Finset (α ⊕ₗ α))} (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {N t b : ℕ}
    (ht : t ≤ N) (htb : N + 1 ≤ t + b)
    (hacyc : ∀ P : Finset α, P.card = t → jf P ∅ ∈ S → Acyc R (linkM S P) (N - t))
    {z : Finset (α ⊕ₗ α) →₀ R} (hz : Bnd R S N t b z) (hbz : bd R z = 0) :
    ∃ w, supp R S (N + 1) w ∧ Bnd R S N (t - 1) b (z - bd R w) := by
  classical
  -- the slices
  let c : Finset α → Finset α →₀ R := fun P => Finsupp.equivFunOnFinite.symm fun M => z (jf P M)
  have hc : ∀ P M, c P M = z (jf P M) := fun P M => rfl
  have hz0 : ∀ s, t < (pl s).card → z s = 0 := fun s hs => by
    by_contra h; exact absurd (hz s h).2.2.1 (by omega)
  have hcyc : ∀ P, P.card = t → bd R (c P) = 0 := by
    intro P hP
    ext M
    have h := congrArg (fun f => f (jf P M)) hbz
    simp only [Finsupp.coe_zero, Pi.zero_apply] at h
    rw [bd_jf] at h
    have h1 : ∑ a ∈ univ \ P, sgn R (insert a P) a * z (jf (insert a P) M) = 0 :=
      Finset.sum_eq_zero fun a ha => by
        rw [hz0 _ (by rw [pl_jf, card_insert_of_notMem (by simpa using ha)]; omega), mul_zero]
    rw [h1, zero_add] at h
    rw [Finsupp.coe_zero, Pi.zero_apply, bd_apply]
    exact ((isUnit_neg_one (α := R)).pow P.card).mul_right_eq_zero.1 h
  have hsupp : ∀ P, P.card = t → supp R (linkM S P) (N - t) (c P) := by
    intro P hP
    rw [supp_iff]
    intro M hM
    obtain ⟨h1, h2, -⟩ := hz _ hM
    refine ⟨h1, ?_⟩
    rw [card_jf] at h2; omega
  have hy : ∀ P, ∃ y : Finset α →₀ R, supp R (linkM S P) (N - t + 1) y ∧
      (P.card = t → bd R y = c P) := by
    intro P
    by_cases hP : P.card = t
    · by_cases hPS : jf P ∅ ∈ S
      · obtain ⟨y, hy1, hy2⟩ := hacyc P hP hPS (c P) (hsupp P hP) (hcyc P hP)
        exact ⟨y, hy1, fun _ => hy2⟩
      · refine ⟨0, supp_zero R _ _, fun _ => ?_⟩
        ext M
        rw [map_zero, Finsupp.coe_zero, Pi.zero_apply, hc]
        by_contra hne
        exact hPS (hS _ (hz _ (Ne.symm hne)).1 _ (jf_subset_jf subset_rfl (empty_subset _)))
    · exact ⟨0, supp_zero R _ _, fun h => absurd h hP⟩
  choose y hy1 hy2 using hy
  let w : Finset (α ⊕ₗ α) →₀ R := Finsupp.equivFunOnFinite.symm fun s =>
    if (pl s).card = t then (-1) ^ t * y (pl s) (mi s) else 0
  have hw : ∀ P M, w (jf P M) = if P.card = t then (-1) ^ t * y P M else 0 := fun P M => by
    simp [w]
  refine ⟨w, ?_, ?_⟩
  · rw [supp_iff]
    intro s hs
    rw [← jf_pl_mi s, hw] at hs
    split_ifs at hs with h
    · obtain ⟨h1, h2⟩ := (supp_iff R).1 (hy1 (pl s)) (mi s) (right_ne_zero_of_mul hs)
      refine ⟨by rw [← jf_pl_mi s]; exact h1, ?_⟩
      rw [card_eq]; omega
    · exact absurd rfl hs
  · intro s hs
    rw [← jf_pl_mi s] at hs ⊢
    set Q := pl s
    set M := mi s
    rw [Finsupp.sub_apply, bd_jf] at hs
    rw [pl_jf, mi_jf, card_jf]
    by_cases hQ : Q.card = t
    · exfalso
      apply hs
      have h1 : ∑ a ∈ univ \ Q, sgn R (insert a Q) a * w (jf (insert a Q) M) = 0 :=
        Finset.sum_eq_zero fun a ha => by
          rw [hw, ite_eq_right (by rw [card_insert_of_notMem (by simpa using ha)]; omega), mul_zero]
      rw [h1, zero_add]
      have h2 : ∑ b ∈ univ \ M, sgn R (insert b M) b * w (jf Q (insert b M)) =
          (-1) ^ t * bd R (y Q) M := by
        rw [bd_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hw, ite_eq_left hQ]; ring
      rw [h2, hy2 Q hQ, hc, hQ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
        one_mul, sub_self]
    · by_cases hQ1 : Q.card + 1 = t
      · by_cases hzs : z (jf Q M) = 0
        · rw [hzs, zero_sub, neg_ne_zero] at hs
          have h2 : ∑ b ∈ univ \ M, sgn R (insert b M) b * w (jf Q (insert b M)) = 0 :=
            Finset.sum_eq_zero fun b _ => by rw [hw, ite_eq_right hQ, mul_zero]
          rw [h2, mul_zero, add_zero] at hs
          obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
          have ha' : a ∉ Q := by simpa using ha
          rw [hw, ite_eq_left (by rw [card_insert_of_notMem ha']; omega)] at hne
          obtain ⟨h1, h2⟩ := (supp_iff R).1 (hy1 _) M
            (right_ne_zero_of_mul (right_ne_zero_of_mul hne))
          refine ⟨hS _ h1 _ (jf_subset_jf (subset_insert _ _) subset_rfl), ?_, by omega, ?_⟩
          · omega
          · omega
        · obtain ⟨h1, h2, h3, h4⟩ := hz _ hzs
          rw [pl_jf, mi_jf, card_jf] at *
          exact ⟨h1, h2, by omega, h4⟩
      · have h1 : ∑ a ∈ univ \ Q, sgn R (insert a Q) a * w (jf (insert a Q) M) = 0 :=
          Finset.sum_eq_zero fun a ha => by
            rw [hw, ite_eq_right (by rw [card_insert_of_notMem (by simpa using ha)]; omega), mul_zero]
        have h2 : ∑ b ∈ univ \ M, sgn R (insert b M) b * w (jf Q (insert b M)) = 0 :=
          Finset.sum_eq_zero fun b _ => by rw [hw, ite_eq_right hQ, mul_zero]
        rw [h1, h2, mul_zero, add_zero, sub_zero] at hs
        obtain ⟨h1, h2, h3, h4⟩ := hz _ hs
        rw [pl_jf, mi_jf, card_jf] at *
        exact ⟨h1, h2, by omega, h4⟩

/-- **Reduction of the minus parts**, the mirror image of `reduce_plus`. -/
theorem reduce_minus {S : Set (Finset (α ⊕ₗ α))} (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {N t a : ℕ}
    (ht : t ≤ N) (hta : N + 1 ≤ t + a)
    (hacyc : ∀ M : Finset α, M.card = t → jf ∅ M ∈ S → Acyc R (linkP S M) (N - t))
    {z : Finset (α ⊕ₗ α) →₀ R} (hz : Bnd R S N a t z) (hbz : bd R z = 0) :
    ∃ w, supp R S (N + 1) w ∧ Bnd R S N a (t - 1) (z - bd R w) := by
  classical
  let c : Finset α → Finset α →₀ R := fun M => Finsupp.equivFunOnFinite.symm fun P => z (jf P M)
  have hc : ∀ P M, c M P = z (jf P M) := fun P M => rfl
  have hz0 : ∀ s, t < (mi s).card → z s = 0 := fun s hs => by
    by_contra h; exact absurd (hz s h).2.2.2 (by omega)
  have hcyc : ∀ M, M.card = t → bd R (c M) = 0 := by
    intro M hM
    ext P
    have h := congrArg (fun f => f (jf P M)) hbz
    simp only [Finsupp.coe_zero, Pi.zero_apply] at h
    rw [bd_jf] at h
    have h1 : ∑ b ∈ univ \ M, sgn R (insert b M) b * z (jf P (insert b M)) = 0 :=
      Finset.sum_eq_zero fun b hb => by
        rw [hz0 _ (by rw [mi_jf, card_insert_of_notMem (by simpa using hb)]; omega), mul_zero]
    rw [h1, mul_zero, add_zero] at h
    rw [Finsupp.coe_zero, Pi.zero_apply, bd_apply]
    simpa only [hc] using h
  have hsupp : ∀ M, M.card = t → supp R (linkP S M) (N - t) (c M) := by
    intro M hM
    rw [supp_iff]
    intro P hP
    obtain ⟨h1, h2, -⟩ := hz _ hP
    refine ⟨h1, ?_⟩
    rw [card_jf] at h2; omega
  have hy : ∀ M, ∃ y : Finset α →₀ R, supp R (linkP S M) (N - t + 1) y ∧
      (M.card = t → bd R y = c M) := by
    intro M
    by_cases hM : M.card = t
    · by_cases hMS : jf ∅ M ∈ S
      · obtain ⟨y, hy1, hy2⟩ := hacyc M hM hMS (c M) (hsupp M hM) (hcyc M hM)
        exact ⟨y, hy1, fun _ => hy2⟩
      · refine ⟨0, supp_zero R _ _, fun _ => ?_⟩
        ext P
        rw [map_zero, Finsupp.coe_zero, Pi.zero_apply, hc]
        by_contra hne
        exact hMS (hS _ (hz _ (Ne.symm hne)).1 _ (jf_subset_jf (empty_subset _) subset_rfl))
    · exact ⟨0, supp_zero R _ _, fun h => absurd h hM⟩
  choose y hy1 hy2 using hy
  let w : Finset (α ⊕ₗ α) →₀ R := Finsupp.equivFunOnFinite.symm fun s =>
    if (mi s).card = t then y (mi s) (pl s) else 0
  have hw : ∀ P M, w (jf P M) = if M.card = t then y M P else 0 := fun P M => by
    simp [w]
  refine ⟨w, ?_, ?_⟩
  · rw [supp_iff]
    intro s hs
    rw [← jf_pl_mi s, hw] at hs
    split_ifs at hs with h
    · obtain ⟨h1, h2⟩ := (supp_iff R).1 (hy1 (mi s)) (pl s) hs
      refine ⟨by rw [← jf_pl_mi s]; exact h1, ?_⟩
      rw [card_eq]; omega
    · exact absurd rfl hs
  · intro s hs
    rw [← jf_pl_mi s] at hs ⊢
    set P := pl s
    set M := mi s
    rw [Finsupp.sub_apply, bd_jf] at hs
    rw [pl_jf, mi_jf, card_jf]
    by_cases hM : M.card = t
    · exfalso
      apply hs
      have h2 : ∑ b ∈ univ \ M, sgn R (insert b M) b * w (jf P (insert b M)) = 0 :=
        Finset.sum_eq_zero fun b hb => by
          rw [hw, ite_eq_right (by rw [card_insert_of_notMem (by simpa using hb)]; omega), mul_zero]
      rw [h2, mul_zero, add_zero]
      have h1 : ∑ a ∈ univ \ P, sgn R (insert a P) a * w (jf (insert a P) M) =
          bd R (y M) P := by
        rw [bd_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hw, ite_eq_left hM]
      rw [h1, hy2 M hM, hc, sub_self]
    · by_cases hM1 : M.card + 1 = t
      · by_cases hzs : z (jf P M) = 0
        · rw [hzs, zero_sub, neg_ne_zero] at hs
          have h1 : ∑ a ∈ univ \ P, sgn R (insert a P) a * w (jf (insert a P) M) = 0 :=
            Finset.sum_eq_zero fun a _ => by rw [hw, ite_eq_right hM, mul_zero]
          rw [h1, zero_add] at hs
          obtain ⟨b, hb, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hs)
          have hb' : b ∉ M := by simpa using hb
          rw [hw, ite_eq_left (by rw [card_insert_of_notMem hb']; omega)] at hne
          obtain ⟨h1, h2⟩ := (supp_iff R).1 (hy1 _) P (right_ne_zero_of_mul hne)
          refine ⟨hS _ h1 _ (jf_subset_jf subset_rfl (subset_insert _ _)), ?_, ?_, by omega⟩
          · omega
          · omega
        · obtain ⟨h1, h2, h3, h4⟩ := hz _ hzs
          rw [pl_jf, mi_jf, card_jf] at *
          exact ⟨h1, h2, h3, by omega⟩
      · have h1 : ∑ a ∈ univ \ P, sgn R (insert a P) a * w (jf (insert a P) M) = 0 :=
          Finset.sum_eq_zero fun a _ => by rw [hw, ite_eq_right hM, mul_zero]
        have h2 : ∑ b ∈ univ \ M, sgn R (insert b M) b * w (jf P (insert b M)) = 0 :=
          Finset.sum_eq_zero fun b hb => by
            rw [hw, ite_eq_right (by rw [card_insert_of_notMem (by simpa using hb)]; omega), mul_zero]
        rw [h1, h2, mul_zero, add_zero, sub_zero] at hs
        obtain ⟨h1, h2, h3, h4⟩ := hz _ hs
        rw [pl_jf, mi_jf, card_jf] at *
        exact ⟨h1, h2, h3, by omega⟩

/-- Iterated reduction of the plus parts from size `t₀ + m` down to `t₀`. -/
theorem reduce_plus_iter {S : Set (Finset (α ⊕ₗ α))} (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
    {N t₀ b : ℕ} (htb : N ≤ t₀ + b)
    (hacyc : ∀ t, t₀ < t → t ≤ N → ∀ P : Finset α, P.card = t → jf P ∅ ∈ S →
      Acyc R (linkM S P) (N - t)) :
    ∀ m, t₀ + m ≤ N → ∀ z : Finset (α ⊕ₗ α) →₀ R, Bnd R S N (t₀ + m) b z → bd R z = 0 →
      ∃ w, supp R S (N + 1) w ∧ Bnd R S N t₀ b (z - bd R w) := by
  intro m
  induction m with
  | zero => intro _ z hz _; exact ⟨0, supp_zero R _ _, by simpa using hz⟩
  | succ m ih =>
    intro hm z hz hbz
    obtain ⟨w₁, hw₁, hz₁⟩ := reduce_plus hS (t := t₀ + (m + 1)) (by omega) (by omega)
      (fun P hP hPS => hacyc _ (by omega) hm P hP hPS) hz hbz
    obtain ⟨w₂, hw₂, hz₂⟩ := ih (by omega) (z - bd R w₁) (by simpa using hz₁)
      (by rw [map_sub, hbz, bd_bd, sub_zero])
    refine ⟨w₁ + w₂, supp_add R hw₁ hw₂, ?_⟩
    rwa [map_add, ← sub_sub]

/-- Iterated reduction of the minus parts from size `t₀ + m` down to `t₀`. -/
theorem reduce_minus_iter {S : Set (Finset (α ⊕ₗ α))} (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
    {N t₀ a : ℕ} (hta : N ≤ t₀ + a)
    (hacyc : ∀ t, t₀ < t → t ≤ N → ∀ M : Finset α, M.card = t → jf ∅ M ∈ S →
      Acyc R (linkP S M) (N - t)) :
    ∀ m, t₀ + m ≤ N → ∀ z : Finset (α ⊕ₗ α) →₀ R, Bnd R S N a (t₀ + m) z → bd R z = 0 →
      ∃ w, supp R S (N + 1) w ∧ Bnd R S N a t₀ (z - bd R w) := by
  intro m
  induction m with
  | zero => intro _ z hz _; exact ⟨0, supp_zero R _ _, by simpa using hz⟩
  | succ m ih =>
    intro hm z hz hbz
    obtain ⟨w₁, hw₁, hz₁⟩ := reduce_minus hS (t := t₀ + (m + 1)) (by omega) (by omega)
      (fun M hM hMS => hacyc _ (by omega) hm M hM hMS) hz hbz
    obtain ⟨w₂, hw₂, hz₂⟩ := ih (by omega) (z - bd R w₁) (by simpa using hz₁)
      (by rw [map_sub, hbz, bd_bd, sub_zero])
    refine ⟨w₁ + w₂, supp_add R hw₁ hw₂, ?_⟩
    rwa [map_add, ← sub_sub]

/-- **Reduction to balanced faces** (deterministic form of Lemma 21): if the minus links of the
plus parts with more than `a` vertices and the plus links of the minus parts with more than `b`
vertices are acyclic in the right degrees, every cycle of `S` with `N ≤ a + b` vertices is
homologous in `S` to a cycle whose faces have plus parts with at most `a` and minus parts with at
most `b` vertices. -/
theorem reduce {S : Set (Finset (α ⊕ₗ α))} (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {N a b : ℕ}
    (hab : N ≤ a + b)
    (hP : ∀ t, a < t → t ≤ N → ∀ P : Finset α, P.card = t → jf P ∅ ∈ S →
      Acyc R (linkM S P) (N - t))
    (hM : ∀ t, b < t → t ≤ N → ∀ M : Finset α, M.card = t → jf ∅ M ∈ S →
      Acyc R (linkP S M) (N - t))
    {z : Finset (α ⊕ₗ α) →₀ R} (hz : supp R S N z) (hbz : bd R z = 0) :
    ∃ w, supp R S (N + 1) w ∧ Bnd R S N a b (z - bd R w) := by
  by_cases ha : N ≤ a
  · by_cases hb : N ≤ b
    · exact ⟨0, supp_zero R _ _, by simpa using (bnd_of_supp R hz).mono R ha hb⟩
    · have hz' := (bnd_of_supp R hz).mono R ha (le_refl N)
      rw [show N = b + (N - b) by omega] at hz'
      obtain ⟨w, hw, hz''⟩ := reduce_minus_iter hS (t₀ := b) (a := a) (by omega) hM (N - b)
        (by omega) z (by convert hz' using 2; omega) hbz
      exact ⟨w, hw, hz''⟩
  · obtain ⟨w₁, hw₁, hz₁⟩ := reduce_plus_iter hS (t₀ := a) (b := N) (by omega) hP (N - a)
      (by omega) z (by rw [show a + (N - a) = N by omega]; exact bnd_of_supp R hz) hbz
    by_cases hb : N ≤ b
    · exact ⟨w₁, hw₁, hz₁.mono R le_rfl hb⟩
    · obtain ⟨w₂, hw₂, hz₂⟩ := reduce_minus_iter hS (t₀ := b) (a := a) (by omega)
        (fun t hbt htN M hM' hMS => hM t hbt htN M hM' hMS) (N - b) (by omega) (z - bd R w₁)
        (by rw [show b + (N - b) = N by omega]; exact hz₁)
        (by rw [map_sub, hbz, bd_bd, sub_zero])
      refine ⟨w₁ + w₂, supp_add R hw₁ hw₂, ?_⟩
      rwa [map_add, ← sub_sub]

/-! ### Mayer–Vietoris and `H̃₀` -/

section Union

variable (R)
variable {β : Type*} [LinearOrder β]

/-- **A chain-level Mayer–Vietoris step.** If `S₁`, `S₂` are closed under subsets, have no
reduced homology in degree `j` (chains with `j + 1` vertices), and `S₁ ∩ S₂` has none in degree
`j - 1`, then `S₁ ∪ S₂` has none in degree `j`. -/
theorem acyc_union {S₁ S₂ : Set (Finset β)} (h₁ : ∀ s ∈ S₁, ∀ t ⊆ s, t ∈ S₁)
    (h₂ : ∀ s ∈ S₂, ∀ t ⊆ s, t ∈ S₂) {j : ℕ} (hA : Acyc R S₁ (j + 1)) (hB : Acyc R S₂ (j + 1))
    (hI : Acyc R (S₁ ∩ S₂) j) : Acyc R (S₁ ∪ S₂) (j + 1) := by
  classical
  intro z hz hbz
  let z₁ := z.filter (· ∈ S₁)
  let z₂ := z - z₁
  have hz₁ : supp R S₁ (j + 1) z₁ := by
    rw [supp_iff]
    intro s hs
    rw [Finsupp.filter_apply] at hs
    split_ifs at hs with h
    · exact ⟨h, ((supp_iff R).1 hz s hs).2⟩
    · exact absurd rfl hs
  have hz₂ : supp R S₂ (j + 1) z₂ := by
    rw [supp_iff]
    intro s hs
    simp only [z₂, Finsupp.sub_apply, z₁, Finsupp.filter_apply] at hs
    split_ifs at hs with h
    · exact absurd (sub_self _) hs
    · rw [sub_zero] at hs
      obtain ⟨h1, h2⟩ := (supp_iff R).1 hz s hs
      exact ⟨h1.resolve_left h, h2⟩
  have hsum : z₁ + z₂ = z := by simp [z₂]
  have hb : bd R z₁ = -bd R z₂ := by
    rw [eq_neg_iff_add_eq_zero, ← map_add, hsum, hbz]
  have hI' : supp R (S₁ ∩ S₂) j (bd R z₁) := by
    rw [supp_iff]
    intro s hs
    obtain ⟨h1, h2⟩ := (supp_iff R).1 (supp_bd R h₁ hz₁) s hs
    have hs' : bd R z₂ s ≠ 0 := by
      rw [hb, Finsupp.neg_apply, neg_ne_zero] at hs; exact hs
    exact ⟨⟨h1, ((supp_iff R).1 (supp_bd R h₂ hz₂) s hs').1⟩, h2⟩
  obtain ⟨u, hu, hbu⟩ := hI _ hI' (bd_bd R z₁)
  obtain ⟨v₁, hv₁, hbv₁⟩ := hA (z₁ - u) (supp_sub R hz₁ (supp_mono R Set.inter_subset_left hu))
    (by rw [map_sub, hbu, sub_self])
  obtain ⟨v₂, hv₂, hbv₂⟩ := hB (z₂ + u) (supp_add R hz₂ (supp_mono R Set.inter_subset_right hu))
    (by rw [map_add, hbu, hb, add_comm, neg_add_cancel])
  refine ⟨v₁ + v₂, supp_add R (supp_mono R Set.subset_union_left hv₁)
    (supp_mono R Set.subset_union_right hv₂), ?_⟩
  rw [map_add, hbv₁, hbv₂, ← hsum]
  abel

/-- The boundary of an edge `{a, b}`, `a < b`, is `{b} - {a}`. -/
theorem bdFace_pair {a b : β} (hab : a < b) :
    bdFace R ({a, b} : Finset β) = single {b} 1 - single {a} 1 := by
  rw [bdFace, sum_pair hab.ne]
  have h1 : ({a, b} : Finset β).erase a = {b} := by
    rw [erase_insert (by simpa using hab.ne)]
  have h2 : ({a, b} : Finset β).erase b = {a} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx, rfl | rfl⟩
      · rfl
      · exact absurd rfl hx
    · rintro rfl; exact ⟨hab.ne, Or.inl rfl⟩
  have hp1 : pos ({a, b} : Finset β) a = 0 := by
    rw [pos, card_eq_zero, filter_eq_empty_iff]
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact lt_irrefl _
    · rw [mem_singleton.1 hx]; exact not_lt.2 hab.le
  have hp2 : pos ({a, b} : Finset β) b = 1 := by
    rw [pos, card_eq_one]
    refine ⟨a, ?_⟩
    ext x
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · exact absurd h (lt_irrefl _)
    · rintro rfl; exact ⟨Or.inl rfl, hab⟩
  rw [h1, h2, sgn, sgn, hp1, hp2]
  simp only [pow_zero, one_smul, pow_one, neg_smul]
  abel

/-- **`H̃₀` of a connected complex.** If every vertex of `S` is joined to the vertex `r` by a
path of edges of `S`, then `S` has no reduced homology in degree `0`. -/
theorem acyc_one_of_reach [Fintype β] {S : Set (Finset β)} {r : β}
    (hreach : ∀ v, {v} ∈ S → Relation.ReflTransGen (fun a b => ({a, b} : Finset β) ∈ S) r v) :
    Acyc R S 1 := by
  classical
  -- every difference `{v} - {r}` bounds
  have hpath : ∀ v, Relation.ReflTransGen (fun a b => ({a, b} : Finset β) ∈ S) r v →
      ∃ y, supp R S 2 y ∧ bd R y = single {v} 1 - single {r} 1 := by
    intro v hv
    induction hv with
    | refl => exact ⟨0, supp_zero R _ _, by simp⟩
    | @tail a b _ hab ih =>
      obtain ⟨y, hy, hby⟩ := ih
      rcases lt_trichotomy a b with h | rfl | h
      · refine ⟨y + single {a, b} 1, supp_add R hy (Finsupp.single_mem_supported R _
          ⟨hab, card_pair h.ne⟩), ?_⟩
        rw [map_add, hby, bd_single_one, bdFace_pair R h]
        abel
      · exact ⟨y, hy, hby⟩
      · refine ⟨y - single {b, a} 1, supp_sub R hy (Finsupp.single_mem_supported R _
          ⟨by rw [pair_comm]; exact hab, card_pair h.ne⟩), ?_⟩
        rw [map_sub, hby, bd_single_one, bdFace_pair R h]
        abel
  intro z hz hbz
  have hsing : ∀ s, z s ≠ 0 → ∃ v, s = {v} ∧ {v} ∈ S := by
    intro s hs
    obtain ⟨h1, h2⟩ := (supp_iff R).1 hz s hs
    obtain ⟨v, rfl⟩ := card_eq_one.1 h2
    exact ⟨v, rfl, h1⟩
  have hY : ∀ s, ∃ y, z s ≠ 0 → supp R S 2 y ∧ bd R y = single s 1 - single {r} 1 := by
    intro s
    by_cases hs : z s = 0
    · exact ⟨0, fun h => absurd hs h⟩
    · obtain ⟨v, rfl, hv⟩ := hsing s hs
      obtain ⟨y, hy⟩ := hpath v (hreach v hv)
      exact ⟨y, fun _ => hy⟩
  choose Y hY using hY
  -- the coefficients sum to zero
  have h0 : ∑ s ∈ z.support, z s = 0 := by
    have h := congrArg (fun f => f ∅) hbz
    simp only [Finsupp.coe_zero, Pi.zero_apply] at h
    rw [bd_apply] at h
    have hsub : z.support ⊆ univ.image (fun v : β => ({v} : Finset β)) := by
      intro s hs
      obtain ⟨v, rfl, -⟩ := hsing s (Finsupp.mem_support_iff.1 hs)
      exact mem_image_of_mem _ (mem_univ v)
    rw [sum_subset hsub (fun s _ hs => Finsupp.notMem_support_iff.1 hs),
      sum_image (fun _ _ _ _ h => singleton_injective h)]
    rw [← h]
    refine Finset.sum_congr (by simp) fun v _ => ?_
    have : sgn R (insert v ∅) v = 1 := by simp [sgn, pos, Finset.filter_singleton]
    rw [this, one_mul]; rfl
  refine ⟨∑ s ∈ z.support, z s • Y s, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun s hs =>
      Submodule.smul_mem _ _ (hY s (Finsupp.mem_support_iff.1 hs)).1
  · rw [map_sum]
    have : ∀ s ∈ z.support, bd R (z s • Y s) = z s • single s 1 - z s • single {r} 1 := by
      intro s hs
      rw [map_smul, (hY s (Finsupp.mem_support_iff.1 hs)).2, smul_sub]
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_smul, h0, zero_smul,
      sub_zero]
    conv_rhs => rw [← Finsupp.sum_single z]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finsupp.smul_single_one]

end Union

end TopComb.SetChain
