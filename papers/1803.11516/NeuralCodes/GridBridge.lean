module

public import NeuralCodes.GridLists

/-!
# Correctness of the grid check for Lemma 4.2

The tuples considered by the list test are exactly the grid nodes once the support and
maximum tests have passed. A table need only record one label for each node and time.
Conversely, the bounds on checked entries make a function with values in the vertex set.
-/

@[expose] public section

namespace NeuralCodes.Grid

variable {n m : ℕ} {C : Code n} {L : Rows}

private def coords (q : Fin n → Fin (m + 1)) : List ℕ :=
  List.ofFn fun i => (q i).val

private theorem coords_injective :
    Function.Injective (coords (n := n) (m := m)) := by
  intro q r h
  funext i
  exact Fin.ext (congrFun (List.ofFn_injective h) i)

private theorem coords_mem (q : Fin n → Fin (m + 1)) : coords q ∈ tuples n m := by
  rw [mem_tuples, coords]
  refine ⟨List.length_ofFn, fun j hj => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
  exact Nat.le_of_lt_succ (q i).isLt

private theorem exists_coords {s : List ℕ} (h : s ∈ tuples n m) :
    ∃ q : Fin n → Fin (m + 1), coords q = s := by
  obtain ⟨he, hm⟩ := mem_tuples.mp h
  subst n
  exact ⟨fun i => ⟨s.get i, Nat.lt_succ_of_le (hm _ (s.get_mem i))⟩, List.ofFn_get s⟩

private theorem coords_get (q : Fin n → Fin (m + 1)) (i : Fin n) :
    (coords q).getD i.val 0 = (q i).val := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
    (show i.val < (coords q).length by simp [coords])]
  simp [coords]

private theorem coords_support (q : Fin n → Fin (m + 1)) :
    (support (coords q)).toFinset = (supp q).image Fin.valEmbedding := by
  ext i
  simp only [List.mem_toFinset, support, List.mem_filter, List.mem_range, coords,
    List.length_ofFn, Finset.mem_image, Fin.valEmbedding_apply, supp,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hi, h⟩
    exact ⟨⟨i, hi⟩, by rw [← coords_get]; exact of_decide_eq_true h, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j.isLt, by rw [← coords_get] at hj; exact decide_eq_true hj⟩

private theorem support_mem (q : Fin n → Fin (m + 1)) (i : Fin n) :
    i.val ∈ support (coords q) ↔ i ∈ supp q := by
  rw [← List.mem_toFinset, coords_support]
  simp [Finset.mem_image, Fin.val_inj]

private theorem coords_near {K : Complex n} (q r : Node K m) :
    Near (coords q.val) (coords r.val) ↔ near q r := by
  have hl : (coords q.val).length = n := List.length_ofFn
  rw [Near, hl]
  constructor
  · intro h i
    simpa only [coords_get] using h i.val i.isLt
  · intro h j hj
    have he := h ⟨j, hj⟩
    rwa [← coords_get, ← coords_get] at he

private theorem row_mem {σ : List ℕ} {c : Finset (Fin n)}
    (he : c.image Fin.valEmbedding = σ.toFinset) (i : Fin n) :
    i.val ∈ σ ↔ i ∈ c := by
  rw [← List.mem_toFinset, ← he]
  simp [Finset.mem_image, Fin.val_inj]

variable (h : wordSet L = C.image (Finset.image Fin.valEmbedding))
include h

private theorem row_word {σ : List ℕ} (hσ : σ ∈ L) :
    ∃ c ∈ C, c.image Fin.valEmbedding = σ.toFinset := by
  apply Finset.mem_image.mp
  rw [← h, wordSet, List.mem_toFinset]
  exact List.mem_map.mpr ⟨σ, hσ, rfl⟩

private theorem word_row {c : Finset (Fin n)} (hc : c ∈ C) :
    ∃ σ ∈ L, c.image Fin.valEmbedding = σ.toFinset := by
  have he : c.image Fin.valEmbedding ∈ wordSet L := by
    rw [h]
    exact Finset.mem_image_of_mem _ hc
  obtain ⟨σ, hσ, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  exact ⟨σ, hσ, heq.symm⟩

private theorem coords_node (hm : 0 < m) (q : Fin n → Fin (m + 1)) :
    IsNode L m (coords q) ↔ (∃ i, q i = Fin.last m) ∧ supp q ∈ C.complex := by
  have hmax : m ∈ coords q ↔ ∃ i, q i = Fin.last m := by
    simp [coords, Fin.ext_iff]
  rw [IsNode, hmax, coords_support, Code.mem_complex]
  constructor
  · rintro ⟨⟨i, hi⟩, σ, hσ, hsub⟩
    obtain ⟨c, hc, he⟩ := row_word h hσ
    rw [← he, Finset.image_subset_image_iff Fin.valEmbedding.injective] at hsub
    have hi' : i ∈ supp q := by
      rw [supp, Finset.mem_filter, hi]
      exact ⟨Finset.mem_univ _, hm⟩
    exact ⟨⟨i, hi⟩, ⟨i, hi'⟩, c, hc, hsub⟩
  · rintro ⟨hmax, _, c, hc, hsub⟩
    obtain ⟨σ, hσ, he⟩ := word_row h hc
    exact ⟨hmax, σ, hσ, he ▸ Finset.image_subset_image hsub⟩

private theorem exists_node (hm : 0 < m) {s : List ℕ} (hs : s ∈ tuples n m)
    (hn : IsNode L m s) : ∃ q : Node C.complex m, coords q.val = s := by
  obtain ⟨q, rfl⟩ := exists_coords hs
  exact ⟨⟨q, (coords_node h hm q).mp hn⟩, rfl⟩

/-- Each successful grid check determines a normalized grid witness. -/
private theorem witness_of_check {v : ℕ} {table : Table} (hc : Check L n m v table) :
    Witness C.complex m := by
  obtain ⟨hm, hv, ⟨row, hrow, hvr⟩, ht⟩ := hc
  have key (q : Node C.complex m) := ht _ (coords_mem q.val) ((coords_node h hm _).mpr q.prop)
  let f (q : Node C.complex m) (t : Fin (m + 1)) : Fin n :=
    ⟨label table (coords q.val) t.val, (key q |>.2.2 t.val (Nat.le_of_lt_succ t.isLt)).1⟩
  refine ⟨hm, ⟨v, hv⟩, f, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, he⟩ := row_word h hrow
    exact Code.mem_complex.mpr ⟨Finset.singleton_nonempty _, c, hc,
      Finset.singleton_subset_iff.mpr ((row_mem he _).mp hvr)⟩
  · intro q
    exact (support_mem q.val _).mp (key q).1
  · intro q
    exact Fin.ext (key q).2.1
  · intro q t
    obtain ⟨-, σ, hσ, hall⟩ := (key q).2.2 t.val (Nat.le_of_lt_succ t.isLt)
    obtain ⟨c, hc, he⟩ := row_word h hσ
    have hp (r : Node C.complex m) (u : Fin (m + 1)) (hr : near q r)
        (hu : close t.val u.val) : f r u ∈ c :=
      (row_mem he _).mp (hall _ (coords_mem r.val) ((coords_node h hm _).mpr r.prop)
        _ (Nat.le_of_lt_succ u.isLt) ((coords_near q r).mpr hr) hu)
    have hself (j : ℕ) : close j j := ⟨Nat.le_add_right .., Nat.le_add_right ..⟩
    exact ⟨c, Code.mem_complex.mpr ⟨⟨_, hp q t (fun _ => hself _) (hself _)⟩,
      c, hc, Finset.Subset.rfl⟩, hp⟩

omit h in
private theorem table_exists {K : Complex n} (f : Node K m → Fin (m + 1) → Fin n) :
    ∃ table : Table, ∀ q t, label table (coords q.val) t.val = (f q t).val := by
  let D := Node K m × Fin (m + 1)
  let key (p : D) := (coords p.1.val, p.2.val)
  let out (p : D) := (f p.1 p.2).val
  have hinj : Function.Injective key := by
    rintro ⟨q, t⟩ ⟨r, u⟩ he
    have eqs := Prod.mk.inj he
    exact Prod.ext (Subtype.ext (coords_injective eqs.1)) (Fin.ext eqs.2)
  let record (p : D) := (key p, out p)
  have hk (d : D) (l : List D) (hd : d ∈ l) :
      (l.map record).lookup (key d) = some (out d) := by
    induction l with
    | nil => contradiction
    | cons p l ih =>
      by_cases he : d = p
      · subst p
        simp [record]
      · rw [List.map_cons, show record p = (key p, out p) from rfl, List.lookup_cons,
          show (key d == key p) = false from beq_eq_false_iff_ne.mpr (hinj.ne he)]
        exact ih ((List.mem_cons.mp hd).resolve_left he)
  refine ⟨(Finset.univ : Finset D).toList.map record, fun q t => ?_⟩
  unfold label
  rw [hk (q, t) _ (by simp)]
  rfl

private theorem check_of_witness (hw : Witness C.complex m) :
    ∃ v table, Check L n m v table := by
  obtain ⟨hm, v, f, hv, hzero, hlast, hnear⟩ := hw
  obtain ⟨table, hf⟩ := table_exists f
  refine ⟨v.val, table, hm, v.isLt, ?_, ?_⟩
  · obtain ⟨-, c, hc, hsub⟩ := Code.mem_complex.mp hv
    obtain ⟨σ, hσ, he⟩ := word_row h hc
    exact ⟨σ, hσ, (row_mem he v).mpr (Finset.singleton_subset_iff.mp hsub)⟩
  · intro x hx hxn
    obtain ⟨q, rfl⟩ := exists_node h hm hx hxn
    refine ⟨?_, ?_, ?_⟩
    · change label table (coords q.val) (0 : Fin (m + 1)).val ∈ _
      rw [hf]
      exact (support_mem q.val _).mpr (hzero q)
    · change label table (coords q.val) (Fin.last m).val = _
      rw [hf, hlast]
    · intro t ht
      let t' : Fin (m + 1) := ⟨t, Nat.lt_succ_of_le ht⟩
      obtain ⟨τ, hτ, hn⟩ := hnear q t'
      obtain ⟨-, c, hc, hs⟩ := Code.mem_complex.mp hτ
      obtain ⟨σ, hσ, he⟩ := word_row h hc
      refine ⟨?_, σ, hσ, ?_⟩
      · exact (hf q t').symm ▸ (f q t').isLt
      · intro y hy hyn u hu hqr htu
        obtain ⟨r, rfl⟩ := exists_node h hm hy hyn
        let u' : Fin (m + 1) := ⟨u, Nat.lt_succ_of_le hu⟩
        change label table (coords r.val) u'.val ∈ _
        rw [hf]
        exact (row_mem he _).mpr (hs (hn r u' ((coords_near q r).mp hqr) htu))

/-- The list-based grid checker for Lemma 4.2 accepts a certificate at scale `m`
exactly when there is a geometric grid witness at that scale. -/
theorem check_iff_witness :
    (∃ v table, Check L n m v table) ↔ Witness C.complex m :=
  ⟨fun ⟨_, _, hc⟩ => witness_of_check h hc, check_of_witness h⟩

end NeuralCodes.Grid
