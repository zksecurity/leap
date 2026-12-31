# For `. common.sh LEAP OUT` with `here`, the folder leap/: succinct-regress/demo in the new directory `out`, with a home of its own, and what
# the tests of `leap succinct` share.
leap=$(realpath -s "$1")
mkdir "$2"
out=$(realpath "$2")
cp -r "$here/succinct-regress/demo" "$out/demo"
cp "$here"/claims-regress/demo/Demo/several*.vclaim "$out/demo/Demo/"
# A home of its own, where vlean is a script that passes everything on, tells of it in calls, and can be told to go wrong.
real=$HOME; export HOME=$out/home
mkdir -p "$HOME/.cache/leap/succinct"
for entry in "$real"/.elan "$real"/.cache/leap/*; do [ "${entry##*/}" = succinct ] || ln -s "$entry" "$HOME/${entry#"$real"/}"; done
tools=$(cd "$real"/.cache/leap/succinct/v4.37.0 && pwd -P)
mkdir "$HOME/.cache/leap/succinct/v4.37.0"
ln -s "$tools/Mathlib.vlean" "$HOME/.cache/leap/succinct/v4.37.0/"
[ ! -d "$tools/cache" ] || ln -s "$tools/cache" "$HOME/.cache/leap/succinct/v4.37.0/"
cat > "$HOME/.cache/leap/succinct/v4.37.0/vlean" <<SH
#!/bin/bash
echo "\$*" >> "$out/calls"
case "\$WRONG \$2" in
  "aggregate aggregate") echo "told to fail" >&2; exit 1 ;;
  "version plan") echo "recording batch starting at 7: reserved kernel name at another address for constant 7" >&2; exit 1 ;;
  "stale hash") echo '{"address":"$(sed -n 's/.*"k":"opening".*"address":"\([0-9a-f]*\)".*/\1/p' "$here/claims-regress/demo/Demo/double_even.vclaim")"}'; exit 0 ;;
  "stale open") while [ "\$1" != -o ]; do shift; done; cp "$here/claims-regress/demo/Demo/double_even.vclaim" "\$2"; exit 0 ;;
  # In the place of a zero-knowledge claim: an ordinary one, and one that permits only the axioms that the proof uses.
  "unsealed seal")
    args=(); while [ \$# -gt 0 ]; do case \$1 in seal) args+=(open) ;; --axioms|--with) shift ;; *) args+=("\$1") ;; esac; shift; done
    set -- "\${args[@]}" ;;
  "tight seal") args=("\$@"); for i in "\${!args[@]}"; do [ "\${args[i]}" != --axioms ] || args[i+1]=none; done; set -- "\${args[@]}" ;;
  "meddle seal") echo other > Bob/sealed.vclaim ;;
  "late seal") echo "-- changed" >> "$out/work/Alice/Even.lean" ;;
  "touch plan") echo "-- changed" >> "$out/demo/Demo/Use.lean" ;;
  "relink open") ln -sfn B "$out/demo/link" ;;
  "meddle open") mkdir -p proofs; echo other > "$out/demo/proofs/meddle.vclaim" ;;
esac
exec "$tools/vlean" "\$@"
SH
chmod +x "$HOME/.cache/leap/succinct/v4.37.0/vlean"
export WRONG=
cd "$out/demo"
fail() { echo "FAILED: $*" >&2; exit 1; }
# has REPORT EXPRESSION: whether the Python expression holds of the JSON report `r`.
has() { python3 -c "import json, sys; r = json.load(open(sys.argv[1])); sys.exit(not ($2))" "$1" || { cat "$1" >&2; fail "$2"; }; }
# refused CODE ARGUMENTS...: the command is refused for this reason, and leaves no claim.
refused() {
  local code=$1; shift
  if "$leap" succinct "$@" --json > "$out/refused.json" 2> "$out/refused.log"; then fail "accepted: $*"; fi
  has "$out/refused.json" "r['error']['code'] == '$code'"
  echo "refused, $code: $*"
}
prove() { "$leap" succinct prove "$@" --json > "$out/report.json" 2> "$out/prove.log" || { cat "$out/prove.log" "$out/report.json" >&2; fail "prove $*"; }; }
apply() { python3 "$here/succinct-regress/apply.py" "$out/report.json"; }
build() { "$leap" build --no-cache > "$out/build.log" 2>&1 || { cat "$out/build.log" >&2; fail "the build"; }; }
