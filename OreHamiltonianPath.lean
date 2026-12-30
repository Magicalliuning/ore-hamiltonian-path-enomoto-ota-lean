module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section

open SimpleGraph
open scoped Finset

namespace EnomotoOtaConjecture

/--
A finite simple graph `G` satisfies the **Ore degree-sum condition** `σ₂(G) ≥ b` if every pair
of distinct non-adjacent vertices has degree sum at least `b`.
-/
def OreDegreeCondition {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : ℕ) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → b ≤ G.degree u + G.degree v

/--
A family of vertex sequences `p : (i : Fin k) → Fin (m i) → V` is an **endvertex path partition**
of `G` with prescribed start vertices `v : Fin k → V` and positive orders `m : Fin k → ℕ` if:
1. each sequence starts at `v i`,
2. consecutive vertices in each sequence are adjacent in `G`, and
3. the combined map `(i, j) ↦ p i j` is a bijection onto `V` (so the sequences form `k`
   vertex-disjoint simple paths partitioning `V`).
-/
def IsEndvertexPathPartition {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (v : Fin k → V) (m : Fin k → ℕ) (hm : ∀ i, 0 < m i)
    (p : (i : Fin k) → Fin (m i) → V) : Prop :=
  (∀ i, p i ⟨0, hm i⟩ = v i) ∧
  (∀ i (j : ℕ) (hj : j + 1 < m i),
    G.Adj (p i ⟨j, Nat.lt_of_succ_lt hj⟩) (p i ⟨j + 1, hj⟩)) ∧
  Function.Bijective (fun x : Σ i : Fin k, Fin (m i) => p x.1 x.2)

end EnomotoOtaConjecture

namespace OreHamiltonianPath

open EnomotoOtaConjecture

/-- A Hamiltonian cycle on `Fin n` (for `0 < n`), given as a permutation whose consecutive
images (cyclically) are adjacent in `G`. -/
def IsHamCycle {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) (c : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, G.Adj (c i) (c ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩)

/-- A Hamiltonian path on `Fin n` starting at `u` and ending at `w`. -/
def IsHamPath {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (p : Equiv.Perm (Fin n)) (u w : Fin n) : Prop :=
  p ⟨0, hn⟩ = u ∧
  p ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = w ∧
  ∀ (j : ℕ) (hj : j + 1 < n), G.Adj (p ⟨j, Nat.lt_of_succ_lt hj⟩) (p ⟨j + 1, hj⟩)

private lemma mod_succ_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (i.1 + 1) % n ≠ i.1 := by
  by_cases h : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt h]; omega
  · have hi : i.1 + 1 = n := by omega
    rw [hi, Nat.mod_self]; omega

/-- Rotation permutation `j ↦ (k + j) % n` on `Fin n`. -/
private def rotPerm {n : ℕ} (hn : 0 < n) (k : ℕ) : Equiv.Perm (Fin n) where
  toFun j := ⟨(k + j.1) % n, Nat.mod_lt _ hn⟩
  invFun j := ⟨(j.1 + n - k % n) % n, Nat.mod_lt _ hn⟩
  left_inv j := by
    ext
    dsimp only
    have h1 : (k + j.1) % n + n - k % n =
        (k + j.1) % n + (n - k % n) := by
      have : k % n < n := Nat.mod_lt _ hn
      omega
    rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : k + j.1 + (n - k % n) = (k / n + 1) * n + j.1 := by
      have hdiv := Nat.div_add_mod k n
      have hlt : k % n < n := Nat.mod_lt _ hn
      have hmul : (k / n + 1) * n = n * (k / n) + n := by ring
      omega
    rw [h2, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  right_inv j := by
    ext
    dsimp only
    have hlt : k % n < n := Nat.mod_lt _ hn
    have h1 : (k + (j.1 + n - k % n) % n) % n = (k + (j.1 + n - k % n)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : k + (j.1 + n - k % n) = (k / n + 1) * n + j.1 := by
      have hdiv := Nat.div_add_mod k n
      have hmul : (k / n + 1) * n = n * (k / n) + n := by ring
      omega
    rw [h2, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]

/-- Reflection permutation `j ↦ (k + n - j) % n` on `Fin n`. -/
private def reflPerm {n : ℕ} (hn : 0 < n) (k : ℕ) : Equiv.Perm (Fin n) where
  toFun j := ⟨(k + n - j.1) % n, Nat.mod_lt _ hn⟩
  invFun j := ⟨(k + n - j.1) % n, Nat.mod_lt _ hn⟩
  left_inv j := by
    ext
    dsimp only
    have hlt : (k + n - j.1) % n < n := Nat.mod_lt _ hn
    have h1 : k + n - (k + n - j.1) % n =
        k + n + (n - (k + n - j.1) % n) - n := by omega
    have hdiv := Nat.div_add_mod (k + n - j.1) n
    have hmod_add : (k + n - (k + n - j.1) % n) % n = j.1 := by
      have h2 : k + n - (k + n - j.1) % n = n * ((k + n - j.1) / n) + j.1 := by
        have hj := j.2
        omega
      rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    exact hmod_add
  right_inv j := by
    ext
    dsimp only
    have hdiv := Nat.div_add_mod (k + n - j.1) n
    have hj := j.2
    have h2 : k + n - (k + n - j.1) % n = n * ((k + n - j.1) / n) + j.1 := by omega
    rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]

/-- Suffix reversal permutation on `Fin n` reversing indices `i+1, ..., n-1`. -/
private def suffixRevPerm {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm (Fin n) where
  toFun j := if h : j.1 ≤ i.1 then j else ⟨n + i.1 - j.1, by omega⟩
  invFun j := if h : j.1 ≤ i.1 then j else ⟨n + i.1 - j.1, by omega⟩
  left_inv j := by
    by_cases h : j.1 ≤ i.1
    · simp [h]
    · have h2 : ¬ n + i.1 - j.1 ≤ i.1 := by omega
      ext
      simp only [h, h2, ↓reduceDIte]
      omega
  right_inv j := by
    by_cases h : j.1 ≤ i.1
    · simp [h]
    · have h2 : ¬ n + i.1 - j.1 ≤ i.1 := by omega
      ext
      simp only [h, h2, ↓reduceDIte]
      omega

/-- Ore crossover step: given a Hamiltonian path from `u` to `w` in `G` with
`G.degree u + G.degree w ≥ n`, close it into a Hamiltonian cycle. -/
private lemma hamCycle_of_hamPath {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Equiv.Perm (Fin n)) (u w : Fin n)
    (hp : IsHamPath (by omega) G p u w)
    (hdeg : n ≤ G.degree u + G.degree w) :
    ∃ q : Equiv.Perm (Fin n), IsHamCycle (by omega) G q := by
  classical
  have hn0 : 0 < n := by omega
  rcases hp with ⟨hp0, hplast, hpadj⟩
  let A : Finset (Fin (n - 1)) :=
    Finset.univ.filter fun i => G.Adj u (p ⟨i.1 + 1, by omega⟩)
  let B : Finset (Fin (n - 1)) :=
    Finset.univ.filter fun i => G.Adj w (p ⟨i.1, by omega⟩)
  have hAcard : A.card = G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun i _ => p ⟨i.1 + 1, by omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact (SimpleGraph.mem_neighborFinset G u _).mpr hi
    · intro i₁ _ i₂ _ h
      have hfin := p.injective h
      have hval : i₁.1 + 1 = i₂.1 + 1 := congrArg Fin.val hfin
      exact Fin.ext (by omega)
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      have hxne : x ≠ u := (G.ne_of_adj hx).symm
      set idx := p.symm x
      have hidx_pos : 0 < idx.1 := by
        by_contra h0
        have hidx0 : idx = ⟨0, hn0⟩ := Fin.ext (by dsimp only; omega)
        have : x = u := by
          calc x = p idx := (p.apply_symm_apply x).symm
            _ = p ⟨0, hn0⟩ := by rw [hidx0]
            _ = u := hp0
        exact hxne this
      refine ⟨⟨idx.1 - 1, by omega⟩, ?_, ?_⟩
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        have hidx_eq : (⟨idx.1 - 1 + 1, by omega⟩ : Fin n) = idx := Fin.ext (by dsimp only; omega)
        rw [hidx_eq, p.apply_symm_apply]
        exact hx
      · have hidx_eq : (⟨idx.1 - 1 + 1, by omega⟩ : Fin n) = idx := Fin.ext (by dsimp only; omega)
        rw [hidx_eq, p.apply_symm_apply]
  have hBcard : B.card = G.degree w := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun i _ => p ⟨i.1, by omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact (SimpleGraph.mem_neighborFinset G w _).mpr hi
    · intro i₁ _ i₂ _ h
      have hfin := p.injective h
      exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hfin)
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      have hxne : x ≠ w := (G.ne_of_adj hx).symm
      set idx := p.symm x
      have hidx_lt : idx.1 < n - 1 := by
        by_contra hge
        have hidx_last : idx = ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ := Fin.ext (by dsimp only; omega)
        have : x = w := by
          calc x = p idx := (p.apply_symm_apply x).symm
            _ = p ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ := by rw [hidx_last]
            _ = w := hplast
        exact hxne this
      refine ⟨⟨idx.1, hidx_lt⟩, ?_, ?_⟩
      · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        have hidx_eq : (⟨idx.1, by omega⟩ : Fin n) = idx := by ext; rfl
        rw [hidx_eq, p.apply_symm_apply]
        exact hx
      · have hidx_eq : (⟨idx.1, by omega⟩ : Fin n) = idx := by ext; rfl
        rw [hidx_eq, p.apply_symm_apply]
  have hinter_nonempty : (A ∩ B).Nonempty := by
    have hunion : (A ∪ B).card ≤ n - 1 := by
      have h1 := Finset.card_le_univ (A ∪ B)
      simpa using h1
    have hsum := Finset.card_union_add_card_inter A B
    have hpos : 0 < (A ∩ B).card := by omega
    exact Finset.card_pos.mp hpos
  obtain ⟨i, hi⟩ := hinter_nonempty
  rw [Finset.mem_inter] at hi
  have hiA : G.Adj u (p ⟨i.1 + 1, by omega⟩) := by
    simpa [A] using hi.1
  have hiB : G.Adj w (p ⟨i.1, by omega⟩) := by
    simpa [B] using hi.2
  refine ⟨(suffixRevPerm i).trans p, fun j => ?_⟩
  simp only [Equiv.trans_apply]
  by_cases hj_last : j.1 = n - 1
  · have hnext : (j.1 + 1) % n = 0 := by rw [hj_last, show n - 1 + 1 = n by omega, Nat.mod_self]
    have hrev_j : suffixRevPerm i j = ⟨i.1 + 1, by omega⟩ := by
      have hnot : ¬ j.1 ≤ i.1 := by omega
      apply Fin.ext
      simp only [suffixRevPerm, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
      omega
    have hrev_0 : suffixRevPerm i ⟨(j.1 + 1) % n, Nat.mod_lt _ hn0⟩ = ⟨0, hn0⟩ := by
      have h0 : 0 ≤ i.1 := Nat.zero_le _
      apply Fin.ext
      simp only [suffixRevPerm, Equiv.coe_fn_mk, hnext, h0, ↓reduceDIte]
    rw [hrev_j, hrev_0, hp0]
    exact hiA.symm
  · have hlt : j.1 + 1 < n := by omega
    have hmod : (j.1 + 1) % n = j.1 + 1 := Nat.mod_eq_of_lt hlt
    have hnext_eq : (⟨(j.1 + 1) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨j.1 + 1, hlt⟩ :=
      Fin.ext hmod
    rw [hnext_eq]
    by_cases hji : j.1 < i.1
    · have h1 : j.1 ≤ i.1 := by omega
      have h2 : j.1 + 1 ≤ i.1 := by omega
      have hrev1 : suffixRevPerm i j = ⟨j.1, j.2⟩ := by
        apply Fin.ext; simp only [suffixRevPerm, Equiv.coe_fn_mk, h1, ↓reduceDIte]
      have hrev2 : suffixRevPerm i ⟨j.1 + 1, hlt⟩ = ⟨j.1 + 1, hlt⟩ := by
        apply Fin.ext; simp only [suffixRevPerm, Equiv.coe_fn_mk, h2, ↓reduceDIte]
      rw [hrev1, hrev2]
      exact hpadj j.1 hlt
    · by_cases hjeq : j.1 = i.1
      · have h1 : j.1 ≤ i.1 := by omega
        have h2 : ¬ j.1 + 1 ≤ i.1 := by omega
        have hrev1 : suffixRevPerm i j = ⟨i.1, by omega⟩ := by
          apply Fin.ext; simp only [suffixRevPerm, Equiv.coe_fn_mk, hjeq, le_refl, ↓reduceDIte]
        have hrev2 : suffixRevPerm i ⟨j.1 + 1, hlt⟩ = ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ := by
          apply Fin.ext; simp only [suffixRevPerm, Equiv.coe_fn_mk, h2, ↓reduceDIte]; omega
        rw [hrev1, hrev2, hplast]
        exact hiB.symm
      · have h1 : ¬ j.1 ≤ i.1 := by omega
        have h2 : ¬ j.1 + 1 ≤ i.1 := by omega
        have hklt : n + i.1 - (j.1 + 1) + 1 < n := by omega
        have hrev1 : suffixRevPerm i j =
            ⟨n + i.1 - (j.1 + 1) + 1, hklt⟩ := by
          apply Fin.ext; simp only [suffixRevPerm, Equiv.coe_fn_mk, h1, ↓reduceDIte]; omega
        have hrev2 : suffixRevPerm i ⟨j.1 + 1, hlt⟩ =
            ⟨n + i.1 - (j.1 + 1), Nat.lt_of_succ_lt hklt⟩ := by
          apply Fin.ext; simp only [suffixRevPerm, Equiv.coe_fn_mk, h2, ↓reduceDIte]
        rw [hrev1, hrev2]
        exact (hpadj (n + i.1 - (j.1 + 1)) hklt).symm

/-- **Ore's theorem (1960)**: Every simple graph on `n ≥ 3` vertices satisfying
`OreDegreeCondition G n` has a Hamiltonian cycle. -/
theorem ore_hamCycle {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hore : OreDegreeCondition G n) :
    ∃ c : Equiv.Perm (Fin n), IsHamCycle (by omega) G c := by
  classical
  have hn0 : 0 < n := by omega
  -- Strong induction on the number of missing edges `n.choose 2 - #G.edgeFinset`.
  suffices h : ∀ m : ℕ, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n.choose 2 - #G.edgeFinset = m → OreDegreeCondition G n →
      ∃ c : Equiv.Perm (Fin n), IsHamCycle hn0 G c by
    exact h (n.choose 2 - #G.edgeFinset) G rfl hore
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm horeG
    by_cases hcomp : ∀ u w : Fin n, u ≠ w → G.Adj u w
    · refine ⟨Equiv.refl (Fin n), fun i => hcomp i ⟨(i.1 + 1) % n, Nat.mod_lt _ hn0⟩ ?_⟩
      intro heq
      exact mod_succ_ne_self (by omega) i (congrArg Fin.val heq).symm
    · push Not at hcomp
      obtain ⟨u, w, huw_ne, huw_nadj⟩ := hcomp
      let G' : SimpleGraph (Fin n) :=
        { Adj := fun x y => G.Adj x y ∨ (x = u ∧ y = w) ∨ (x = w ∧ y = u)
          symm := ⟨fun x y hxy => by
            rcases hxy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl h.symm
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          loopless := ⟨fun x hx => by
            rcases hx with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
            · exact G.loopless.irrefl x h
            · exact huw_ne h
            · exact huw_ne h.symm⟩ }
      have hle : G ≤ G' := fun x y h => Or.inl h
      have hdeg_le : ∀ x : Fin n, G.degree x ≤ G'.degree x := fun x => by
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card fun y hy =>
          (SimpleGraph.mem_neighborFinset G' x y).mpr (hle ((SimpleGraph.mem_neighborFinset G x y).mp hy))
      have horeG' : OreDegreeCondition G' n := by
        intro x y hxy hnadj'
        have hnadj : ¬ G.Adj x y := fun h => hnadj' (Or.inl h)
        have h1 := horeG hxy hnadj
        have hx := hdeg_le x
        have hy := hdeg_le y
        omega
      have hssub : G.edgeFinset ⊂ G'.edgeFinset := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro e he
          induction e using Sym2.ind with | _ x y =>
          exact SimpleGraph.mem_edgeFinset.mpr (hle (SimpleGraph.mem_edgeFinset.mp he))
        · intro heq
          have hmem' : s(u, w) ∈ G'.edgeFinset :=
            SimpleGraph.mem_edgeFinset.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          rw [← heq] at hmem'
          exact huw_nadj (SimpleGraph.mem_edgeFinset.mp hmem')
      have hlt_edges : #G.edgeFinset < #G'.edgeFinset := Finset.card_lt_card hssub
      have hle_ch : #G'.edgeFinset ≤ n.choose 2 := by
        simpa using SimpleGraph.card_edgeFinset_le_card_choose_two (G := G')
      have hm' : n.choose 2 - #G'.edgeFinset < m := by omega
      obtain ⟨c, hc⟩ := ih (n.choose 2 - #G'.edgeFinset) hm' G' rfl horeG'
      by_cases hall : ∀ i : Fin n, G.Adj (c i) (c ⟨(i.1 + 1) % n, Nat.mod_lt _ hn0⟩)
      · exact ⟨c, hall⟩
      · push Not at hall
        obtain ⟨i₀, hi₀_nadj⟩ := hall
        have hi₀_adj' := hc i₀
        have hi₀_cases :
            (c i₀ = u ∧ c ⟨(i₀.1 + 1) % n, Nat.mod_lt _ hn0⟩ = w) ∨
            (c i₀ = w ∧ c ⟨(i₀.1 + 1) % n, Nat.mod_lt _ hn0⟩ = u) := by
          rcases hi₀_adj' with h | h | h
          · exact absurd h hi₀_nadj
          · exact Or.inl h
          · exact Or.inr h
        have hother_adj : ∀ i : Fin n, i ≠ i₀ →
            G.Adj (c i) (c ⟨(i.1 + 1) % n, Nat.mod_lt _ hn0⟩) := by
          intro i hi_ne
          rcases hc i with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h
          · rcases hi₀_cases with ⟨hu0, _⟩ | ⟨hw0, hu1⟩
            · exact absurd (c.injective (h1.trans hu0.symm)) hi_ne
            · have hi_eq : i = ⟨(i₀.1 + 1) % n, Nat.mod_lt _ hn0⟩ :=
                c.injective (h1.trans hu1.symm)
              have hi_next : (⟨(i.1 + 1) % n, Nat.mod_lt _ hn0⟩ : Fin n) = i₀ :=
                c.injective (h2.trans hw0.symm)
              have hstep : ((i₀.1 + 1) % n + 1) % n = i₀.1 := by
                have := congrArg Fin.val hi_next
                simpa [hi_eq] using this
              have hmod2 : (i₀.1 + 2) % n = i₀.1 := by
                rw [show i₀.1 + 2 = (i₀.1 + 1) + 1 by omega, Nat.add_mod,
                  show ((i₀.1 + 1) % n + 1 % n) % n = ((i₀.1 + 1) % n + 1) % n by
                    rw [Nat.mod_eq_of_lt (by omega : 1 < n)]]
                exact hstep
              have : (i₀.1 + 2) % n ≠ i₀.1 := by
                by_cases hlt2 : i₀.1 + 2 < n
                · rw [Nat.mod_eq_of_lt hlt2]; omega
                · have hsub : i₀.1 + 2 = n + (i₀.1 + 2 - n) := by omega
                  have hlt3 : i₀.1 + 2 - n < n := by omega
                  rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hlt3]; omega
              exact absurd hmod2 this
          · rcases hi₀_cases with ⟨hu0, hw1⟩ | ⟨hw0, _⟩
            · have hi_eq : i = ⟨(i₀.1 + 1) % n, Nat.mod_lt _ hn0⟩ :=
                c.injective (h1.trans hw1.symm)
              have hi_next : (⟨(i.1 + 1) % n, Nat.mod_lt _ hn0⟩ : Fin n) = i₀ :=
                c.injective (h2.trans hu0.symm)
              have hstep : ((i₀.1 + 1) % n + 1) % n = i₀.1 := by
                have := congrArg Fin.val hi_next
                simpa [hi_eq] using this
              have hmod2 : (i₀.1 + 2) % n = i₀.1 := by
                rw [show i₀.1 + 2 = (i₀.1 + 1) + 1 by omega, Nat.add_mod,
                  show ((i₀.1 + 1) % n + 1 % n) % n = ((i₀.1 + 1) % n + 1) % n by
                    rw [Nat.mod_eq_of_lt (by omega : 1 < n)]]
                exact hstep
              have : (i₀.1 + 2) % n ≠ i₀.1 := by
                by_cases hlt2 : i₀.1 + 2 < n
                · rw [Nat.mod_eq_of_lt hlt2]; omega
                · have hsub : i₀.1 + 2 = n + (i₀.1 + 2 - n) := by omega
                  have hlt3 : i₀.1 + 2 - n < n := by omega
                  rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hlt3]; omega
              exact absurd hmod2 this
            · exact absurd (c.injective (h1.trans hw0.symm)) hi_ne
        have hpath : ∃ p : Equiv.Perm (Fin n), IsHamPath hn0 G p u w := by
          rcases hi₀_cases with ⟨hu0, hw1⟩ | ⟨hw0, hu1⟩
          · refine ⟨(reflPerm hn0 i₀.1).trans c, ?_, ?_, ?_⟩
            · simp only [Equiv.trans_apply, reflPerm, Equiv.coe_fn_mk, Nat.sub_zero,
                Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
              exact hu0
            · simp only [Equiv.trans_apply, reflPerm, Equiv.coe_fn_mk]
              have heq : (i₀.1 + n - (n - 1)) % n = (i₀.1 + 1) % n := by congr 1; omega
              simpa [heq] using hw1
            · intro j hj
              simp only [Equiv.trans_apply, reflPerm, Equiv.coe_fn_mk]
              set k : Fin n := ⟨(i₀.1 + n - (j + 1)) % n, Nat.mod_lt _ hn0⟩
              have hk_ne : k ≠ i₀ := by
                intro heq
                have hval : (i₀.1 + n - (j + 1)) % n = i₀.1 := congrArg Fin.val heq
                by_cases hlt' : i₀.1 + n - (j + 1) < n
                · rw [Nat.mod_eq_of_lt hlt'] at hval; omega
                · have hsub : i₀.1 + n - (j + 1) = n + (i₀.1 - (j + 1)) := by omega
                  rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval
                  omega
              have hk_next : (⟨(k.1 + 1) % n, Nat.mod_lt _ hn0⟩ : Fin n) =
                  ⟨(i₀.1 + n - j) % n, Nat.mod_lt _ hn0⟩ := by
                ext
                dsimp only [k]
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                congr 1
                omega
              have hadj := hother_adj k hk_ne
              rw [hk_next] at hadj
              exact hadj.symm
          · refine ⟨(rotPerm hn0 (i₀.1 + 1)).trans c, ?_, ?_, ?_⟩
            · simp only [Equiv.trans_apply, rotPerm, Equiv.coe_fn_mk, add_zero]
              exact hu1
            · simp only [Equiv.trans_apply, rotPerm, Equiv.coe_fn_mk]
              have heq : (i₀.1 + 1 + (n - 1)) % n = i₀.1 := by
                rw [show i₀.1 + 1 + (n - 1) = i₀.1 + n by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
              simpa [heq] using hw0
            · intro j hj
              simp only [Equiv.trans_apply, rotPerm, Equiv.coe_fn_mk]
              set k : Fin n := ⟨(i₀.1 + 1 + j) % n, Nat.mod_lt _ hn0⟩
              have hk_ne : k ≠ i₀ := by
                intro heq
                have hval : (i₀.1 + 1 + j) % n = i₀.1 := congrArg Fin.val heq
                by_cases hlt' : i₀.1 + 1 + j < n
                · rw [Nat.mod_eq_of_lt hlt'] at hval; omega
                · have hsub : i₀.1 + 1 + j = n + (i₀.1 + 1 + j - n) := by omega
                  rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval
                  omega
              have hk_next : (⟨(k.1 + 1) % n, Nat.mod_lt _ hn0⟩ : Fin n) =
                  ⟨(i₀.1 + 1 + (j + 1)) % n, Nat.mod_lt _ hn0⟩ := by
                ext
                dsimp only [k]
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                congr 1
              have hadj := hother_adj k hk_ne
              rwa [hk_next] at hadj
        obtain ⟨p, hp⟩ := hpath
        exact hamCycle_of_hamPath hn G p u w hp (horeG huw_ne huw_nadj)

/-- Proof of `EnomotoOtaConjecture.enomoto_ota_conjecture.variants.k_eq_one`. -/
theorem k_eq_one_proof :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (v : Fin 1 → V) (m : Fin 1 → ℕ) (hm : ∀ i, 0 < m i),
      (∑ i, m i = Fintype.card V) →
      OreDegreeCondition G (Fintype.card V) →
      ∃ p : (i : Fin 1) → Fin (m i) → V,
        IsEndvertexPathPartition G v m hm p := by
  classical
  intro V _ G _ v m hm hsum hore
  have hm0 : m 0 = Fintype.card V := by
    simpa [Fin.sum_univ_one] using hsum
  set n := Fintype.card V
  have hn_pos : 0 < n := by rw [← hm0]; exact hm 0
  let e : Fin n ≃ V := (Fintype.equivFin V).symm
  -- Helper to turn any bijection `f : Fin n ≃ V` starting at `v 0` with consecutive edges
  -- into an `IsEndvertexPathPartition`.
  have mkPartition : ∀ (f : Fin n ≃ V),
      f ⟨0, hn_pos⟩ = v 0 →
      (∀ (j : ℕ) (hj : j + 1 < n),
        G.Adj (f ⟨j, Nat.lt_of_succ_lt hj⟩) (f ⟨j + 1, hj⟩)) →
      ∃ p : (i : Fin 1) → Fin (m i) → V, IsEndvertexPathPartition G v m hm p := by
    intro f hf0 hfadj
    refine ⟨fun i j => f ⟨j.1, lt_of_lt_of_eq j.2 (by rw [Subsingleton.elim i 0]; exact hm0)⟩, ?_, ?_, ?_⟩
    · intro i
      rw [Subsingleton.elim i 0]
      exact hf0
    · intro i j hj
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact hfadj j (by omega)
    · constructor
      · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
        have hi₁ : i₁ = 0 := Subsingleton.elim i₁ 0
        have hi₂ : i₂ = 0 := Subsingleton.elim i₂ 0
        subst hi₁ hi₂
        have hfin := f.injective h
        have hval : j₁.1 = j₂.1 := congrArg (Fin.val : Fin n → ℕ) hfin
        congr 1
        exact Fin.ext hval
      · intro x
        set j := f.symm x
        refine ⟨⟨0, ⟨j.1, by omega⟩⟩, ?_⟩
        simp only [j, Fin.eta, Equiv.apply_symm_apply]
  by_cases hn1 : n = 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine mkPartition e (Subsingleton.elim _ _) fun j hj => by omega
  · by_cases hn2 : n = 2
    · have h01 : e ⟨0, hn_pos⟩ ≠ e ⟨1, by omega⟩ := fun h => by
        have hval := congrArg Fin.val (e.injective h)
        dsimp only at hval
        omega
      have hall : ∀ x : V, x = e ⟨0, hn_pos⟩ ∨ x = e ⟨1, by omega⟩ := fun x => by
        have hlt := (e.symm x).2
        have hcases : (e.symm x).1 = 0 ∨ (e.symm x).1 = 1 := by omega
        rcases hcases with h0 | h1
        · left; calc x = e (e.symm x) := (e.apply_symm_apply x).symm
            _ = e ⟨0, hn_pos⟩ := congrArg e (Fin.ext h0)
        · right; calc x = e (e.symm x) := (e.apply_symm_apply x).symm
            _ = e ⟨1, by omega⟩ := congrArg e (Fin.ext h1)
      have hadj01 : G.Adj (e ⟨0, hn_pos⟩) (e ⟨1, by omega⟩) := by
        by_contra hnadj
        have hdeg0 : ∀ x : V, G.degree x = 0 := fun x => by
          rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
          · exact G.loopless.irrefl _ hy
          · exact hnadj hy
          · exact hnadj hy.symm
          · exact G.loopless.irrefl _ hy
        have h := hore h01 hnadj
        rw [hdeg0, hdeg0] at h
        omega
      let f : Fin n ≃ V :=
        if v 0 = e ⟨0, hn_pos⟩ then e else (Equiv.swap ⟨0, hn_pos⟩ ⟨1, by omega⟩).trans e
      refine mkPartition f ?_ ?_
      · dsimp only [f]
        split_ifs with h
        · exact h.symm
        · simp only [Equiv.trans_apply, Equiv.swap_apply_left]
          rcases hall (v 0) with h0 | h1
          · exact absurd h0 h
          · exact h1.symm
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        dsimp only [f]
        split_ifs with h
        · exact hadj01
        · simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
          exact hadj01.symm
    · have hn3 : 3 ≤ n := by omega
      let Gfin : SimpleGraph (Fin n) := SimpleGraph.comap e G
      have hdeg_eq : ∀ i : Fin n, Gfin.degree i = G.degree (e i) := fun i => by
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
        · intro j hj
          exact (SimpleGraph.mem_neighborFinset G (e i) (e j)).mpr
            ((SimpleGraph.mem_neighborFinset Gfin i j).mp hj)
        · intro j₁ _ j₂ _ h; exact e.injective h
        · intro y hy
          refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
          rw [SimpleGraph.mem_neighborFinset]
          show G.Adj (e i) (e (e.symm y))
          rw [e.apply_symm_apply]
          exact (SimpleGraph.mem_neighborFinset G (e i) y).mp hy
      have horeFin : OreDegreeCondition Gfin n := by
        intro a b hab hnadj
        have h1 := hore (fun h => hab (e.injective h)) hnadj
        rw [hdeg_eq a, hdeg_eq b]
        exact h1
      obtain ⟨c, hc⟩ := ore_hamCycle hn3 Gfin horeFin
      set k₀ := (c.symm (e.symm (v 0))).1
      let f : Fin n ≃ V := ((rotPerm hn_pos k₀).trans c).trans e
      refine mkPartition f ?_ ?_
      · simp only [f, Equiv.trans_apply, rotPerm, Equiv.coe_fn_mk, add_zero,
          Nat.mod_eq_of_lt (c.symm (e.symm (v 0))).2, k₀, Fin.eta, Equiv.apply_symm_apply]
      · intro j hj
        simp only [f, Equiv.trans_apply, rotPerm, Equiv.coe_fn_mk]
        set idx : Fin n := ⟨(k₀ + j) % n, Nat.mod_lt _ hn_pos⟩
        have hnext : (⟨(idx.1 + 1) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
            ⟨(k₀ + (j + 1)) % n, Nat.mod_lt _ hn_pos⟩ := by
          ext
          dsimp only [idx]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1
        have hadj := hc idx
        rw [hnext] at hadj
        exact hadj

end OreHamiltonianPath
