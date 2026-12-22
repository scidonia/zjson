/-
Master checker and soundness/dispatch theorems for the concrete Ryu
table floor-sharpness certificates.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuIntervalProof
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTableCertChunk0
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTableCertChunk1
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTableCertChunk2
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTableCertChunk3
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTableCertChunk4
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTableCertChunk5
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTableCertChunk6
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTableCertChunk7
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTableCertChunk8
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTableCertChunk9
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTableCertChunk10
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTableCertChunk11
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTableCertChunk12
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTableCertChunk13
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTableCertChunk14
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTableCertChunk15
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTableCertChunk16
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTableCertChunk17
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTableCertChunk18
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTableCertChunk19
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTableCertChunk20
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTableCertChunk21
set_option autoImplicit false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1000
set_option maxRecDepth 1000000
namespace Zjson.Theory.ZigSubset.Encoder

private theorem zigNatLtDivSuccMul (n d : Nat) (hd : 0 < d) :
    n < (n / d + 1) * d := by
  have hm := Nat.mod_lt n hd
  have hdec := Nat.div_add_mod n d
  rw [Nat.mul_comm] at hdec
  have h1 : (n / d + 1) * d = (n / d) * d + d := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [h1]
  omega

theorem zigFareyCertOk_spec (loNum loDen hiNum hiDen p1 q1 p2 q2 : Nat)
    (h : zigFareyCertOk loNum loDen hiNum hiDen p1 q1 p2 q2 = true) :
    0 < q1 ∧ 0 < q2 ∧ q1 ≤ zigTableCertN ∧ q2 ≤ zigTableCertN ∧
    p2 * q1 = p1 * q2 + 1 ∧ zigTableCertN < q1 + q2 ∧
    p1 * loDen ≤ loNum * q1 ∧ hiNum * q2 < p2 * hiDen := by
  unfold zigFareyCertOk at h
  simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

theorem zigPosCertOk_sharp (e p1 q1 p2 q2 U : Nat)
    (hcert : zigPosCertOk e p1 q1 p2 q2 = true)
    (hU : 0 < U) (hUN : U ≤ zigTableCertN) :
    (U * ((2 ^ (124 + zigPow5Bits (zigPosStep3Q e)) /
        5 ^ (zigPosStep3Q e)) + 1)) / 2 ^ zigPosStep3J e ≤
      (U * 2 ^ (124 + zigPow5Bits (zigPosStep3Q e))) /
        (5 ^ (zigPosStep3Q e) * 2 ^ zigPosStep3J e) := by
  unfold zigPosCertOk at hcert
  dsimp only at hcert
  have hspec := zigFareyCertOk_spec _ _ _ _ _ _ _ _ hcert
  rcases hspec with ⟨hq1, hq2, hq1N, hq2N, hdet, hNlt, hlo, hhi⟩
  have hBpos : 0 < 5 ^ zigPosStep3Q e := Nat.pow_pos (by decide : 0 < 5)
  have hMpos : 0 < 2 ^ zigPosStep3J e := Nat.two_pow_pos _
  exact farey_floor_hi_le_lo
    (2 ^ (124 + zigPow5Bits (zigPosStep3Q e)))
    (5 ^ (zigPosStep3Q e) * 2 ^ zigPosStep3J e)
    (2 ^ (124 + zigPow5Bits (zigPosStep3Q e)) / 5 ^ (zigPosStep3Q e) + 1)
    (2 ^ zigPosStep3J e)
    p1 q1 p2 q2 zigTableCertN U
    (Nat.mul_pos hBpos hMpos) hMpos hq1 hq2 hq1N hq2N hdet hNlt hlo hhi
    hU hUN

theorem zigNegCertOk_down (n p1 q1 p2 q2 U : Nat)
    (hcert : zigNegCertOk n p1 q1 p2 q2 = true)
    (hU : 0 < U) (hUN : U ≤ zigTableCertN) :
    (U * (5 ^ zigNegStep3I n * 2 ^ 125)) /
        (2 ^ zigPow5Bits (zigNegStep3I n) * 2 ^ zigNegStep3J n) ≤
      (U * ((5 ^ zigNegStep3I n * 2 ^ 125) /
        2 ^ zigPow5Bits (zigNegStep3I n))) / 2 ^ zigNegStep3J n := by
  unfold zigNegCertOk at hcert
  dsimp only at hcert
  have hspec := zigFareyCertOk_spec _ _ _ _ _ _ _ _ hcert
  rcases hspec with ⟨hq1, hq2, hq1N, hq2N, hdet, hNlt, hlo_q, hhi_q⟩
  have hBpos : 0 < 2 ^ zigPow5Bits (zigNegStep3I n) := Nat.two_pow_pos _
  have hMpos : 0 < 2 ^ zigNegStep3J n := Nat.two_pow_pos _
  have hA_lt : 5 ^ zigNegStep3I n * 2 ^ 125 <
      ((5 ^ zigNegStep3I n * 2 ^ 125) /
        2 ^ zigPow5Bits (zigNegStep3I n) + 1) *
        2 ^ zigPow5Bits (zigNegStep3I n) :=
    zigNatLtDivSuccMul _ _ hBpos
  have hAq2 : (5 ^ zigNegStep3I n * 2 ^ 125) * q2 <
      (((5 ^ zigNegStep3I n * 2 ^ 125) /
        2 ^ zigPow5Bits (zigNegStep3I n) + 1) * q2) *
        2 ^ zigPow5Bits (zigNegStep3I n) := by
    have h := Nat.mul_lt_mul_of_pos_right hA_lt hq2
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  have hBq2 : (((5 ^ zigNegStep3I n * 2 ^ 125) /
        2 ^ zigPow5Bits (zigNegStep3I n) + 1) * q2) *
        2 ^ zigPow5Bits (zigNegStep3I n) <
      p2 * (2 ^ zigPow5Bits (zigNegStep3I n) * 2 ^ zigNegStep3J n) := by
    have h := Nat.mul_lt_mul_of_pos_right hhi_q hBpos
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  have hhi_A : (5 ^ zigNegStep3I n * 2 ^ 125) * q2 <
      p2 * (2 ^ zigPow5Bits (zigNegStep3I n) * 2 ^ zigNegStep3J n) :=
    Nat.lt_trans hAq2 hBq2
  exact farey_floor_hi_le_lo
    ((5 ^ zigNegStep3I n * 2 ^ 125) / 2 ^ zigPow5Bits (zigNegStep3I n))
    (2 ^ zigNegStep3J n)
    (5 ^ zigNegStep3I n * 2 ^ 125)
    (2 ^ zigPow5Bits (zigNegStep3I n) * 2 ^ zigNegStep3J n)
    p1 q1 p2 q2 zigTableCertN U
    hMpos (Nat.mul_pos hBpos hMpos) hq1 hq2 hq1N hq2N hdet hNlt hlo_q hhi_A
    hU hUN

theorem zigNegCertOk_up (n p1 q1 p2 q2 U : Nat)
    (hcert : zigNegCertOk n p1 q1 p2 q2 = true)
    (hU : 0 < U) (hUN : U ≤ zigTableCertN) :
    (U * ((5 ^ zigNegStep3I n * 2 ^ 125) /
        2 ^ zigPow5Bits (zigNegStep3I n) + 1)) / 2 ^ zigNegStep3J n ≤
      (U * (5 ^ zigNegStep3I n * 2 ^ 125)) /
        (2 ^ zigPow5Bits (zigNegStep3I n) * 2 ^ zigNegStep3J n) := by
  unfold zigNegCertOk at hcert
  dsimp only at hcert
  have hspec := zigFareyCertOk_spec _ _ _ _ _ _ _ _ hcert
  rcases hspec with ⟨hq1, hq2, hq1N, hq2N, hdet, hNlt, hlo_q, hhi_q⟩
  have hBpos : 0 < 2 ^ zigPow5Bits (zigNegStep3I n) := Nat.two_pow_pos _
  have hMpos : 0 < 2 ^ zigNegStep3J n := Nat.two_pow_pos _
  have hdivle : ((5 ^ zigNegStep3I n * 2 ^ 125) /
      2 ^ zigPow5Bits (zigNegStep3I n)) *
        2 ^ zigPow5Bits (zigNegStep3I n) ≤ 5 ^ zigNegStep3I n * 2 ^ 125 :=
    Nat.div_mul_le_self _ _
  have h1 : (p1 * 2 ^ zigNegStep3J n) * 2 ^ zigPow5Bits (zigNegStep3I n) ≤
      (((5 ^ zigNegStep3I n * 2 ^ 125) /
          2 ^ zigPow5Bits (zigNegStep3I n)) * q1) *
        2 ^ zigPow5Bits (zigNegStep3I n) :=
    Nat.mul_le_mul_right (2 ^ zigPow5Bits (zigNegStep3I n)) hlo_q
  have h2 : (((5 ^ zigNegStep3I n * 2 ^ 125) /
          2 ^ zigPow5Bits (zigNegStep3I n)) * q1) *
        2 ^ zigPow5Bits (zigNegStep3I n) ≤
      (5 ^ zigNegStep3I n * 2 ^ 125) * q1 := by
    have h := Nat.mul_le_mul_right q1 hdivle
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  have hlo_A : p1 *
      (2 ^ zigPow5Bits (zigNegStep3I n) * 2 ^ zigNegStep3J n) ≤
      (5 ^ zigNegStep3I n * 2 ^ 125) * q1 := by
    have h3 := Nat.le_trans h1 h2
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h3
  exact farey_floor_hi_le_lo
    (5 ^ zigNegStep3I n * 2 ^ 125)
    (2 ^ zigPow5Bits (zigNegStep3I n) * 2 ^ zigNegStep3J n)
    ((5 ^ zigNegStep3I n * 2 ^ 125) / 2 ^ zigPow5Bits (zigNegStep3I n) + 1)
    (2 ^ zigNegStep3J n)
    p1 q1 p2 q2 zigTableCertN U
    (Nat.mul_pos hBpos hMpos) hMpos hq1 hq2 hq1N hq2N hdet hNlt hlo_A hhi_q
    hU hUN

def zigPosRecords : List (Nat × Nat × Nat × Nat × Nat) :=
  zigPosPilotCerts ++ zigPosCertsChunk1 ++ zigPosCertsChunk2 ++
  zigPosCertsChunk3 ++ zigPosCertsChunk4 ++ zigPosCertsChunk5 ++
  zigPosCertsChunk6 ++ zigPosCertsChunk7 ++ zigPosCertsChunk8 ++
  zigPosCertsChunk9 ++ zigPosCertsChunk10 ++ zigPosCertsChunk11 ++
  zigPosCertsChunk12 ++ zigPosCertsChunk13 ++ zigPosCertsChunk14 ++
  zigPosCertsChunk15 ++ zigPosCertsChunk16 ++ zigPosCertsChunk17 ++
  zigPosCertsChunk18 ++ zigPosCertsChunk19 ++ zigPosCertsChunk20 ++
  zigPosCertsChunk21

def zigNegRecords : List (Nat × Nat × Nat × Nat × Nat) :=
  zigNegPilotCerts ++ zigNegCertsChunk1 ++ zigNegCertsChunk2 ++
  zigNegCertsChunk3 ++ zigNegCertsChunk4 ++ zigNegCertsChunk5 ++
  zigNegCertsChunk6 ++ zigNegCertsChunk7 ++ zigNegCertsChunk8 ++
  zigNegCertsChunk9 ++ zigNegCertsChunk10 ++ zigNegCertsChunk11 ++
  zigNegCertsChunk12 ++ zigNegCertsChunk13 ++ zigNegCertsChunk14 ++
  zigNegCertsChunk15 ++ zigNegCertsChunk16 ++ zigNegCertsChunk17 ++
  zigNegCertsChunk18 ++ zigNegCertsChunk19 ++ zigNegCertsChunk20 ++
  zigNegCertsChunk21

private theorem zigListGetDMem {α : Type} [Inhabited α] (l : List α) :
    ∀ i : Nat, i < l.length → l.getD i default ∈ l := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
      intro i hi
      cases i with
      | zero => simp [List.getD]
      | succ j =>
          have hj : j < l.length := by simpa using hi
          simpa [List.getD] using List.mem_cons_of_mem a (ih j hj)

theorem zigPosRecords_all :
    zigPosRecords.all (fun c =>
      match c with
      | (e, p1, q1, p2, q2) => zigPosCertOk e p1 q1 p2 q2) = true := by
  simp only [zigPosRecords, List.all_append]
  simp [zigPosPilotCertAll, zigPosCertsChunk1All, zigPosCertsChunk2All,
    zigPosCertsChunk3All, zigPosCertsChunk4All, zigPosCertsChunk5All,
    zigPosCertsChunk6All, zigPosCertsChunk7All, zigPosCertsChunk8All,
    zigPosCertsChunk9All, zigPosCertsChunk10All, zigPosCertsChunk11All,
    zigPosCertsChunk12All, zigPosCertsChunk13All, zigPosCertsChunk14All,
    zigPosCertsChunk15All, zigPosCertsChunk16All, zigPosCertsChunk17All,
    zigPosCertsChunk18All, zigPosCertsChunk19All, zigPosCertsChunk20All,
    zigPosCertsChunk21All]

theorem zigNegRecords_all :
    zigNegRecords.all (fun c =>
      match c with
      | (n, p1, q1, p2, q2) => zigNegCertOk n p1 q1 p2 q2) = true := by
  simp only [zigNegRecords, List.all_append]
  simp [zigNegPilotCertAll, zigNegCertsChunk1All, zigNegCertsChunk2All,
    zigNegCertsChunk3All, zigNegCertsChunk4All, zigNegCertsChunk5All,
    zigNegCertsChunk6All, zigNegCertsChunk7All, zigNegCertsChunk8All,
    zigNegCertsChunk9All, zigNegCertsChunk10All, zigNegCertsChunk11All,
    zigNegCertsChunk12All, zigNegCertsChunk13All, zigNegCertsChunk14All,
    zigNegCertsChunk15All, zigNegCertsChunk16All, zigNegCertsChunk17All,
    zigNegCertsChunk18All, zigNegCertsChunk19All, zigNegCertsChunk20All,
    zigNegCertsChunk21All]

theorem zigPosRecords_length : zigPosRecords.length = 970 := by decide
theorem zigNegRecords_length : zigNegRecords.length = 1077 := by decide

def zigSeqAux (start : Nat) : List (Nat × Nat × Nat × Nat × Nat) → Bool
  | [] => true
  | c :: cs => decide (c.1 = start) && zigSeqAux (start + 1) cs

def zigPosSeqOk : Bool := zigSeqAux 0 zigPosRecords
def zigNegSeqOk : Bool := zigSeqAux 1 zigNegRecords

theorem zigPosSeqOk_true : zigPosSeqOk = true := by decide
theorem zigNegSeqOk_true : zigNegSeqOk = true := by decide

private theorem zigSeqAux_getD {start : Nat}
    (l : List (Nat × Nat × Nat × Nat × Nat)) (h : zigSeqAux start l = true) :
    ∀ i : Nat, i < l.length →
      (l.getD i default).1 = start + i := by
  induction l generalizing start with
  | nil => intro i hi; simp at hi
  | cons c cs ih =>
      intro i hi
      unfold zigSeqAux at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      cases i with
      | zero =>
          have h1 : (c :: cs).getD 0 default = c := by simp [List.getD]
          rw [h1]
          simpa using h.1
      | succ j =>
          have hj : j < cs.length := by simpa using hi
          have hget : ((c :: cs).getD (j + 1) default).1 =
              (cs.getD j default).1 := by simp [List.getD]
          rw [hget]
          have hrec := ih h.2 j hj
          omega

private theorem zigPosCertValid (e : Nat) (he : e ≤ 969) :
    ∃ p1 q1 p2 q2 : Nat, zigPosCertOk e p1 q1 p2 q2 = true := by
  have hlen := zigPosRecords_length
  have hmem := zigListGetDMem zigPosRecords e (by omega)
  have hpred := List.all_eq_true.mp zigPosRecords_all _ hmem
  have hseq := zigSeqAux_getD zigPosRecords zigPosSeqOk_true e (by omega)
  rcases hc : zigPosRecords.getD e default with ⟨ef, p1, q1, p2, q2⟩
  rw [hc] at hpred hseq
  dsimp only at hpred hseq
  have hef : ef = e := by omega
  rw [hef] at hpred
  exact ⟨p1, q1, p2, q2, hpred⟩

private theorem zigNegCertValid (n : Nat) (hn : 1 ≤ n) (hnle : n ≤ 1077) :
    ∃ p1 q1 p2 q2 : Nat, zigNegCertOk n p1 q1 p2 q2 = true := by
  have hlen := zigNegRecords_length
  have hmem := zigListGetDMem zigNegRecords (n - 1) (by omega)
  have hpred := List.all_eq_true.mp zigNegRecords_all _ hmem
  have hseq := zigSeqAux_getD zigNegRecords zigNegSeqOk_true (n - 1) (by omega)
  rcases hc : zigNegRecords.getD (n - 1) default with ⟨ef, p1, q1, p2, q2⟩
  rw [hc] at hpred hseq
  dsimp only at hpred hseq
  have hef : ef = n := by omega
  rw [hef] at hpred
  exact ⟨p1, q1, p2, q2, hpred⟩

theorem zigPosSharp_all (e : Nat) (he : e ≤ 969) (U : Nat)
    (hU : 0 < U) (hUN : U ≤ zigTableCertN) :
    (U * ((2 ^ (124 + zigPow5Bits (zigPosStep3Q e)) /
        5 ^ (zigPosStep3Q e)) + 1)) / 2 ^ zigPosStep3J e ≤
      (U * 2 ^ (124 + zigPow5Bits (zigPosStep3Q e))) /
        (5 ^ (zigPosStep3Q e) * 2 ^ zigPosStep3J e) := by
  obtain ⟨p1, q1, p2, q2, hcert⟩ := zigPosCertValid e he
  exact zigPosCertOk_sharp e p1 q1 p2 q2 U hcert hU hUN

theorem zigNegSharp_down_all (n : Nat) (hn : 1 ≤ n) (hnle : n ≤ 1077)
    (U : Nat) (hU : 0 < U) (hUN : U ≤ zigTableCertN) :
    (U * (5 ^ zigNegStep3I n * 2 ^ 125)) /
        (2 ^ zigPow5Bits (zigNegStep3I n) * 2 ^ zigNegStep3J n) ≤
      (U * ((5 ^ zigNegStep3I n * 2 ^ 125) /
        2 ^ zigPow5Bits (zigNegStep3I n))) / 2 ^ zigNegStep3J n := by
  obtain ⟨p1, q1, p2, q2, hcert⟩ := zigNegCertValid n hn hnle
  exact zigNegCertOk_down n p1 q1 p2 q2 U hcert hU hUN

theorem zigNegSharp_up_all (n : Nat) (hn : 1 ≤ n) (hnle : n ≤ 1077)
    (U : Nat) (hU : 0 < U) (hUN : U ≤ zigTableCertN) :
    (U * ((5 ^ zigNegStep3I n * 2 ^ 125) /
        2 ^ zigPow5Bits (zigNegStep3I n) + 1)) / 2 ^ zigNegStep3J n ≤
      (U * (5 ^ zigNegStep3I n * 2 ^ 125)) /
        (2 ^ zigPow5Bits (zigNegStep3I n) * 2 ^ zigNegStep3J n) := by
  obtain ⟨p1, q1, p2, q2, hcert⟩ := zigNegCertValid n hn hnle
  exact zigNegCertOk_up n p1 q1 p2 q2 U hcert hU hUN

end Zjson.Theory.ZigSubset.Encoder
