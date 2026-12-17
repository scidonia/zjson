/-
# The synthetic producer control for the public entry's decode fallback

`decodeNativeOut` returns the reference parser's error on a refusal, and the
producer's own header refusal only when the reference *accepts* the same bytes.
No release corpus row reaches that second branch.  This executable links a fake
`leanllvm_json_tape_native` that answers every call with a header-only refusal
(status 1 `invalid`, reason 3 `badLiteral`, offset 0, found 0, literal selector
2 = `false`), and calls `parseBytesNativeTape Limits.default` on `{}`.  The
reference accepts `{}`, so the entry must report the fake header's
`producerRefusal 1 3 0 0 2` — `.invalid (.badLiteral 0 (literal "false"))` —
proving the fallback branch decodes the header it is given rather than replaying
a reference refusal.

The release executable's own row for the same bytes is `.ok` at two tokens; the
oracle in `public-run.sh` checks both rows.  This module is not part of the
release lane and is never counted in the differential's agreement summary.
-/
import LeanLLVM.JSON.ParseNative
import LeanLLVM.JSON.Parse

set_option autoImplicit false

namespace Zjson.ReleaseFast.Differential.PublicEntryProducerControl

open LeanLLVM
open LeanLLVM.JSON

def hexDigit (v : Nat) : Char :=
  if v < 10 then Char.ofNat ('0'.toNat + v)
  else Char.ofNat ('a'.toNat + (v - 10))

def hexN (digits v : Nat) : String :=
  String.ofList ((List.range digits).map (fun i =>
    hexDigit ((v / 16 ^ (digits - 1 - i)) % 16)))

def hexBytes (bs : ByteArray) : String :=
  if bs.size = 0 then "-" else String.intercalate "" (bs.toList.map (fun b => hexN 2 b.toNat))

def rejectText : Reject → String
  | .unexpectedEnd p => "unexpectedEnd:" ++ toString p
  | .unexpectedByte p b => "unexpectedByte:" ++ toString p ++ ":" ++ toString b.toNat
  | .badLiteral p lit => "badLiteral:" ++ toString p ++ ":" ++ hexBytes lit
  | .badNumber p => "badNumber:" ++ toString p
  | .unterminatedString p => "unterminatedString:" ++ toString p
  | .badEscape p => "badEscape:" ++ toString p
  | .badUTF8 p => "badUTF8:" ++ toString p
  | .unpairedSurrogate p => "unpairedSurrogate:" ++ toString p
  | .noncharacter p => "noncharacter:" ++ toString p
  | .controlCharacter p => "controlCharacter:" ++ toString p
  | .expectedColon p => "expectedColon:" ++ toString p
  | .expectedComma p => "expectedComma:" ++ toString p
  | .expectedCloseBracket p => "expectedCloseBracket:" ++ toString p
  | .expectedCloseBrace p => "expectedCloseBrace:" ++ toString p
  | .trailingData p => "trailingData:" ++ toString p
  | .byteOrderMark => "byteOrderMark"

def errorText : ParseError → String
  | .invalid r => "invalid:" ++ rejectText r
  | .inputTooLong => "inputTooLong"
  | .depthExceeded => "depthExceeded"
  | .outOfCapacity => "outOfCapacity"

def errorStatus : ParseError → String
  | .invalid _ => "invalid"
  | .inputTooLong => "inputTooLong"
  | .depthExceeded => "depthExceeded"
  | .outOfCapacity => "outOfCapacity"

/-- `{}`, the document the reference accepts and the fake producer refuses. -/
def document : ByteArray := ByteString.literal [0x7b, 0x7d]

/-- `false`, the literal selector 2 denotes. -/
def literalFalse : ByteArray := ByteString.literal [0x66, 0x61, 0x6c, 0x73, 0x65]

/-- The expected header refusal: status 1, reason 3, offset 0, found 0, lit 2. -/
def expectedRefusal : ParseError := .invalid (.badLiteral 0 literalFalse)

/-- Whether an entry result is exactly the expected header refusal. -/
def isExpected : Except ParseError NativeTape → Bool
  | .error (.invalid (.badLiteral p lit)) => p = 0 && lit.toList = literalFalse.toList
  | _ => false

def runMain : IO Unit := do
  let refAccepts :=
    match parseBytes Limits.default document with
    | .ok _ => true
    | .error _ => false
  let native := parseBytesNativeTape Limits.default document
  let seen :=
    match native with
    | .ok _ => "ok"
    | .error e => errorStatus e
  let seenError :=
    match native with
    | .ok _ => "none"
    | .error e => errorText e
  let ok := refAccepts && isExpected native
  IO.println <| String.intercalate "\t"
    [ "control", "producer-refusal"
    , "source=empty-object"
    , "limits=1048576,128,1048576"
    , "ref=" ++ (if refAccepts then "ok" else "refused")
    , "status=" ++ seen
    , "error=" ++ seenError
    , "expected=" ++ errorText expectedRefusal
    , "class=" ++ (if ok then "pass" else "fail") ]
  if ok then
    return
  else
    IO.eprintln "producer-control: the entry did not report the fake header refusal"
    IO.Process.exit 1

end Zjson.ReleaseFast.Differential.PublicEntryProducerControl

def main : IO Unit :=
  Zjson.ReleaseFast.Differential.PublicEntryProducerControl.runMain
