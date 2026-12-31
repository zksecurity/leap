#!/usr/bin/env bash
# succinct-gpu-regress.sh LEAP OUT: `leap succinct prove --gpu`, with LEAP as for succinct-regress.sh, in the new directory OUT. The machine is
# this one, by an sshd of the test's own with a folder of OUT for the login's home, and vlean's command there is
# succinct-regress/machine-prove, which proves on the CPU. So it needs OpenSSH's server, and what succinct-regress.sh needs.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
. "$here/succinct-regress/common.sh" "$1" "$2"

# Two machines, box and second, each by a port of its own. What they are told to do is in `asked` and `asked-second`. With a stage in
# `drop`, the connection to box ends in the middle of that, once.
cp -r "$out/demo" "$out/twin"
machine=$out/machine; second=$out/second; ssh=$out/ssh; mkdir "$machine" "$second" "$ssh"
ssh-keygen -q -t ed25519 -N "" -f "$ssh/host"; ssh-keygen -q -t ed25519 -N "" -f "$ssh/key"
read -r port other < <(python3 -c '
import socket
both = [socket.socket() for _ in range(2)]
for s in both: s.bind(("127.0.0.1", 0))
print(*(s.getsockname()[1] for s in both))')
cat > "$ssh/shell" <<SH
#!/bin/bash
script=\$SSH_ORIGINAL_COMMAND
if [ "\${SSH_CONNECTION##* }" = $other ]; then export HOME=$second; cd "\$HOME"; echo "\$script" >> $out/asked-second; exec bash -c "\$script"; fi
export HOME=$machine; cd "\$HOME"; echo "\$script" >> $out/asked
stage=\$(cat $out/drop 2> /dev/null)
lose() { rm $out/drop; kill \$PPID; exit; }
case "\$stage \$script" in
  "upload sh -c 'cat >"*) file=\${script##* }; head -c 100000 >> "\${file%\'}"; lose ;;
  "damage sh -c 'cat >"*) rm $out/drop; file=\${script##* }; bash -c "\$script"; printf x | dd of="\${file%\'}" bs=1 seek=1000 conv=notrunc status=none; exit ;;
  "start sh -c 'exec vlean-gpu/prove vlean-gpu/"*) lose ;;
  "prove sh -c 'exec vlean-gpu/prove vlean-gpu/"*) bash -c "\$script" & sleep 2; lose ;;
  "fetch sh -c 'tail -c"*) bash -c "\$script" | head -c 5000; sleep 1; lose ;;
esac
exec bash -c "\$script"
SH
chmod +x "$ssh/shell"
printf '%s\n' "Port $port" "Port $other" "ListenAddress 127.0.0.1" "HostKey $ssh/host" "AuthorizedKeysFile $ssh/key.pub" "PidFile $ssh/pid" "StrictModes no" "UsePAM no" "ForceCommand $ssh/shell" > "$ssh/server"
printf '%s\n' "Host box" "Port $port" "Host second" "Port $other" "Host nobody" "Port 1" \
  "Host *" "HostName 127.0.0.1" "IdentityFile $ssh/key" "IdentitiesOnly yes" "UserKnownHostsFile $ssh/known" "StrictHostKeyChecking accept-new" "LogLevel ERROR" > "$ssh/client"
mkdir "$out/bin"; printf '#!/bin/bash\nexec /usr/bin/ssh -F %q "$@"\n' "$ssh/client" > "$out/bin/ssh"; chmod +x "$out/bin/ssh"; export PATH=$out/bin:$PATH
"$(command -v sshd || echo /usr/sbin/sshd)" -f "$ssh/server" -E "$ssh/log"
trap 'kill "$(cat "$ssh/pid")"; rm -f "$machine/vlean-gpu/settings" "$second/vlean-gpu/settings"' EXIT
problem() { has "$out/refused.json" "'$1' in r['error']['message']"; }
lost() { echo "$1" > "$out/drop"; refused gpu prove "${@:2}"; problem "the connection to box was lost"; [ ! -e "$out/drop" ] || fail "the connection was not lost at $1"; }
calls() { grep -c "$1" "$out/$2" || true; }

# What cannot work says so before anything is built.
for wrong in "--gpu -oProxyCommand=x" "--gpu box --gpu box"; do
  if "$leap" succinct prove --theorem goal $wrong -o no.vclaim 2> "$out/refused.log"; then fail "accepted: $wrong"; else [ $? = 2 ] || fail "the status of $wrong"; fi
done
if "$leap" succinct open --theorem goal --gpu box -o no.vclaim 2> /dev/null; then fail "open with a machine"; fi
refused gpu prove --theorem goal --gpu nobody -o no.vclaim; problem "cannot be reached"
refused gpu prove --theorem goal --gpu box -o no.vclaim; problem "ssh box \\'git clone"
mkdir "$machine/vlean"; refused gpu prove --theorem goal --gpu box -o no.vclaim; problem "This goes on with the setup"; rmdir "$machine/vlean"
mkdir "$machine/vlean-gpu"; cp "$here/succinct-regress/machine-prove" "$machine/vlean-gpu/prove"
# The prover starts systemd scopes, for which it has to reach the user's systemd.
(umask 077; printf 'export %s=%q\n' TOOLS "$tools" CALLS "$out/proved" XDG_CACHE_HOME "$tools/cache" PATH "$PATH" \
  XDG_RUNTIME_DIR "${XDG_RUNTIME_DIR:-/run/user/$(id -u)}" DBUS_SESSION_BUS_ADDRESS "${DBUS_SESSION_BUS_ADDRESS:-}" > "$machine/vlean-gpu/settings")
printf '{"k":"header","after":"%064d"}\n' 0 > "$machine/vlean-gpu/Mathlib.vlean"
refused gpu prove --theorem goal --gpu box -o no.vclaim; problem "another proof of Mathlib"; problem "git pull"
ln -sf "$tools/Mathlib.vlean" "$machine/vlean-gpu/Mathlib.vlean"
[ ! -e .lake/leap/set ] || fail "a machine that cannot prove was found after the build"

# A dry run says whether the machine is ready, and uploads nothing.
touch "$machine/vlean-gpu/broken"
prove --theorem goal --gpu box -o no.vclaim --dry-run
has "$out/report.json" "r['gpu']['host'] == 'box' and not r['gpu']['ready'] and 'no GPU found' in r['gpu']['problem'] and r['theorems']"
refused gpu prove --theorem goal --gpu box -o no.vclaim; problem "no GPU found"
rm "$machine/vlean-gpu/broken"
prove --theorem goal --gpu box -o no.vclaim --dry-run
has "$out/report.json" "r['gpu'] == {'host': 'box', 'ready': True, 'device': 'stand-in', 'problem': None}"
[ ! -e "$machine/vlean-gpu/jobs" ] || fail "a dry run left something on the machine"
echo "a machine that is not ready, and one that is: told"

cp -a "$machine/vlean-gpu" "$second/"

# The connection is lost at each stage. The same command goes on: nothing is sent, proved or fetched twice.
job=(--theorem goal --gpu box -o proofs/goal.vclaim)
lost upload "${job[@]}"
echo damage > "$out/drop"; refused gpu prove "${job[@]}"; problem "was damaged on its way"
[ "$(calls "cat >>" asked)" = 1 ] || { cat "$out/asked" >&2; fail "the upload did not go on"; }
# A file that is damaged on the machine later is sent again, and what has been made of it is not used.
damage() { printf x | dd of="$(ls "$machine"/vlean-gpu/jobs/*/export-*)" bs=1 seek=1000 conv=notrunc status=none; }
lost start "${job[@]}"; damage; sent=$(calls "cat >" asked)
lost prove "${job[@]}"; damage
# But not while something still works on it.
touch "$machine/vlean-gpu/stuck"; refused gpu prove "${job[@]}"; problem "cannot stop"; rm "$machine/vlean-gpu/stuck"
[ -d "$(echo "$machine"/vlean-gpu/jobs/*/work)" ] && [ "$(calls prove proved)" = 1 ] || fail "work that could not be stopped"
[ "$(calls "cat >" asked)" = $((sent + 1)) ] || fail "a damaged file was not sent again"
lost fetch "${job[@]}"
[ "$(calls "cat >" asked)" = $((sent + 2)) ] && [ "$(calls prove proved)" = 2 ] || fail "what was made of a damaged file was used"
# Another checkout with the same work has its own on the machine, and leaves this one's alone.
(cd "$out/twin"; prove "${job[@]}")
cmp <(ls -d .lake/succinct/unfinished/*-*) <(cd "$out/twin"; grep -o '\.lake/succinct/unfinished/[0-9a-f]*-[0-9a-f]*' "$out/calls" | sort -u) || fail "the other checkout has other work"
[ "$(ls "$machine/vlean-gpu/jobs" | wc -l)" = 1 ] || fail "another checkout changed the work on the machine"
sent=$(calls "cat >" asked)
prove "${job[@]}"
[ "$(calls "cat >" asked)" = "$sent" ] || fail "something was sent twice"
[ "$(calls prove proved)" = 3 ] || fail "something was proved twice"
grep -q "tail -c +5001 " "$out/asked" || { cat "$out/asked" >&2; fail "the download did not go on"; }
has "$out/report.json" "r['claim']['theorems'] == ['goal'] and 'gpu' not in r"
[ -z "$(ls "$machine/vlean-gpu/jobs")" ] || fail "a finished job is still on the machine"
apply; build
echo "a lost connection: went on"

# On top of the project's proofs, and of claims that it takes in.
prove --theorem Demo.double_even --gpu box -o proofs/even.vclaim
grep -q -- "--initial vlean-gpu/jobs/[0-9a-f-]*/from-[0-9a-f]* " "$out/asked" || { cat "$out/asked" >&2; fail "the proof to go on from"; }
apply; build
rm -rf .lake
prove --theorem use_double --gpu box -o proofs/use.vclaim
apply; build
echo "on top of proofs and claims: proved"

# Nothing that comes back is trusted. Here it is the proof of another job: first one that goes on from another proof, then one that
# goes on from the same. The project's finished proofs stay as they are.
finished() { ls .lake/succinct/proofs .lake/succinct/runs; }
again() { local folder; folder=$(python3 -c 'import json, re, sys; print(re.search("To have it proved again, delete (.*)[.]", json.load(open(sys.argv[1]))["error"]["message"])[1])' "$out/refused.json"); [ -e "$folder/gpu.vlean" ] || fail "no proof in $folder"; rm -r "$folder"; }
wrong() {
  mv "$machine/vlean-gpu/prove" "$machine/vlean-gpu/real"
  printf '#!/bin/bash\n[ "$1" != --ready ] || exec vlean-gpu/real "$@"\nwhile [ $# -gt 0 ]; do [ "$1" != -o ] || cp %q "$2"; shift; done\n' "$1" > "$machine/vlean-gpu/prove"
  chmod +x "$machine/vlean-gpu/prove"
  refused prover prove --theorem em_used --gpu box -o proofs/em.vclaim; problem "$2"; again
  [ ! -e proofs/em.vclaim ] && [ "$(finished)" = "$before" ] || fail "a proof of something else was taken"
  mv "$machine/vlean-gpu/real" "$machine/vlean-gpu/prove"
}
before=$(finished)
wrong "$PWD/.lake/succinct/proofs/0002.vlean" "putting the proofs together"
WRONG=aggregate refused prover prove --theorem only_simp --gpu box -o proofs/simp.vclaim; problem "To have it proved again"
extension=$(ls .lake/succinct/unfinished/*/gpu.vlean)
wrong "$PWD/$extension" "writing the claim"
echo "a wrong proof: refused"

# A proof that is here needs no machine. Another one is only asked whether it is ready, and keeps what it has.
others=$second/vlean-gpu/jobs/$(basename "$(dirname "$extension")"); mkdir -p "$others"; proved=$(calls prove proved); : > "$out/asked-second"
prove --theorem only_simp --gpu second -o proofs/simp.vclaim
[ "$(calls prove proved)" = "$proved" ] && [ "$(wc -l < "$out/asked-second")" = 1 ] && [ -d "$others" ] || { cat "$out/asked-second" >&2; fail "a proof from another machine"; }
apply; build
# From box to second and back, once the proof is here: box is not asked, keeps its work, and leap says how to delete that.
job=(--theorem em_used -o proofs/em.vclaim)
lost prove --gpu box "${job[@]}"; asked=$(wc -l < "$out/asked")
WRONG=aggregate refused prover prove --gpu second "${job[@]}"; problem "box still has work"
[ "$(wc -l < "$out/asked")" = "$asked" ] && [ "$(ls "$second/vlean-gpu/jobs")" = "$(basename "$others")" ] || fail "the work on two machines"
prove --gpu box "${job[@]}"
[ "$(wc -l < "$out/asked")" = $((asked + 1)) ] && [ -d "$(echo "$machine"/vlean-gpu/jobs/*/work)" ] || { tail -n 5 "$out/asked" >&2; fail "work on box that this did not need"; }
delete=$(sed -n 's/^box still has work.* To delete it: //p' "$out/prove.log"); [ -n "$delete" ] || { cat "$out/prove.log" >&2; fail "work that is left"; }
touch "$machine/vlean-gpu/stuck"; if bash -c "$delete" 2> /dev/null; then fail "deleted while something works on it"; fi; rm "$machine/vlean-gpu/stuck"
[ -d "$(echo "$machine"/vlean-gpu/jobs/*/work)" ] || fail "deleted while something works on it"
bash -c "$delete" || fail "$delete"
[ -z "$(ls "$machine/vlean-gpu/jobs")" ] || fail "the work is still there"
apply; build
echo "two machines: told apart"

# Only the export and proofs went to the machine.
python3 - "$out/asked" "$out/asked-second" <<'PY' || fail "something else was sent"
import re, sys
sent = [line for path in sys.argv[1:] for line in open(path) if "'cat >" in line]
sys.exit(not sent or any(not re.fullmatch(r"sh -c 'cat >>? vlean-gpu/jobs/[0-9a-f]{12}-[0-9a-f]{12}-[0-9a-f]{16}/(export|from|base)-[0-9a-f]{16}\.part'\n", line) for line in sent))
PY
