import GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Mixing.PermutationCode
import GaussianModel.MaassForms.HardSubspace.Letters

/- Isolated call sites from constantterm/gln 9924a353b78b, with surrounding
   hypotheses restated. See LICENSE for the Apache 2.0 terms for GLN code. -/
open Maass.HardSubspace₂ (Bits)
open Maass.HardSubspace₂.SeparatingFlags₂.Mixing
open BlockPermutationCode Equiv Finset

#check Maass.HardSubspace₂.Permutations.exists_greedy
#check exists_perms
#check exists_perms_sharp
#print axioms exists_perms
#print axioms card_close_mul_le
#print axioms exists_perms_sharp

-- Derive the entire old signature from the new one.
example {α Λ : Type} [Fintype α] [Fintype Λ] [DecidableEq Λ] {r n : ℕ}
    (l : 3 ≤ n) (e : Fintype.card Λ = 2 ^ (4 * n))
    (h : Fintype.card α ≤ 2 ^ (n * Fintype.card (Fin r × Λ))) :
    ∃ π : α → Perm (Fin r × Λ), (∀ a i, (π a i).1 = i.1) ∧
      Pairwise fun a b => Fintype.card (Fin r × Λ) < 2 * hammingDist (π a ·) (π b ·) :=
  exists_perms_sharp (by omega : 2 ≤ n) e
    (h.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (by omega))))

-- Use the exported ball bound with explicit coordinate functions.
example {Λ : Type} [Fintype Λ] [DecidableEq Λ] {r n : ℕ} (hn : 2 ≤ n)
    (hm : Fintype.card Λ = 2 ^ (4 * n)) (u : Fin r → Perm Λ) :
    (#{v : Fin r → Perm Λ | 2 * hammingDist (fun x : Fin r × Λ => u x.1 x.2)
      (fun x => v x.1 x.2) ≤ Fintype.card (Fin r × Λ)} : ℝ) *
        2 ^ ((2*n-2) * Fintype.card (Fin r × Λ)) ≤
      ((Fintype.card Λ).factorial : ℝ) ^ r :=
  card_close_mul_le hn hm u

-- The boundary n = 2, with the full index cardinality for arbitrary r.
example (r : ℕ) :
    ∃ π : Fin (2 ^ (2 * (r * 256))) → Perm (Fin r × Fin 256), (∀ a i, (π a i).1 = i.1) ∧
      Pairwise fun a b => Fintype.card (Fin r × Fin 256) < 2 * hammingDist (π a ·) (π b ·) :=
  exists_perms_sharp (n := 2) le_rfl (by simp) (by simp)

-- Zero blocks allow just one index, never two.
example : ∃ π : Fin 1 → Perm (Fin 0 × Fin 256), (∀ a i, (π a i).1 = i.1) ∧
    Pairwise fun a b => Fintype.card (Fin 0 × Fin 256) < 2 * hammingDist (π a ·) (π b ·) :=
  exists_perms_sharp (n := 2) le_rfl (by simp) (by simp)
example : ¬ (Fintype.card (Fin 2) ≤ 2 ^ ((2*2-2) * Fintype.card (Fin 0 × Fin 256))) := by simp

-- Ramanujan/HardFields/Flags.lean
example (n : ℕ → ℕ) : True := by
  choose! π _ apart using fun N (l : 3 ≤ n N) (size : 2 ^ N = n N * 2 ^ (4 * n N)) =>
    exists_perms (α := Bits (2 ^ N)) (Λ := Bits (4 * n N)) (r := 1) l (by simp) (by simp [size])
  trivial

-- AllRanks/Code/Hard.lean
example (n r l : ℕ) (n3 : 3 ≤ n) (lo : l ≤ n * ((r + 1) * 2 ^ (4 * n))) : True := by
  obtain ⟨π, blocks, apart⟩ := exists_perms (α := Bits l) (Λ := Bits (4 * n)) (r := r + 1) n3 (by simp) (by simpa using Nat.pow_le_pow_right two_pos lo)
  trivial

-- SteinbergForms/Descent/Transport/HardFlags/SeparatingFlags.lean
example (n m l : ℕ) (three : 3 ≤ n) (en : m + 1 = n) (hi : l ≤ (m + 1) * 2 ^ (4 * (m + 1))) : True := by
  obtain ⟨π, -, apart⟩ := exists_perms (α := Bits l) (Λ := Bits (4 * n)) (r := 1) three (by simp) (by simpa using Nat.pow_le_pow_right two_pos (en ▸ hi))
  trivial
