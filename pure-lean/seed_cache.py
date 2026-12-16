"""One-time import of outputs of the pre-cache clean build, per successful job."""
from pathlib import Path
import json
import os
import shutil
import subprocess
import tarfile
import tempfile
import time
import zipfile

from rebuild import pair, path

REPO = 'trinitylabs-ai/thomson-n11'
RUN = 49851286073
HEAD = '7ee7a117b2a3bcff43894ac126ed369abee1ab42'
# Input digests computed on the original checkout. Never label old binaries
# with changed source keys, and never use an arbitrary "latest" workflow.
JOBS = {
    'graphs': (153610935841, 'cc1924fa3b17cd9e2a44ecdcd952d049cb548e55ce23d394fda3f3271a3103b4'),
    'radius': (153610936701, 'ed147ad2c9be469bc74a16d6855b40388216e41fbbb530d12c571fc6c5651ff0'),
    'pair':   (153610936711, 'ae1b233a58f8255261ed779b9ddb6d1dc5dad56d22f17612387ca941224c9f4f')
}


def extract(stream, stage, target, keys):
    expected = {stage+'/out/'+path(k, '.olean') for k in keys}
    with tarfile.open(fileobj=stream, mode='r|') as tar:
        for f in tar:
            if f.isdir() and (f.name == stage+'/out' or f.name.startswith(stage+'/out/')):
                continue
            pair.need(f.isfile() and f.name in expected and f.size > 0, f.name)
            expected.remove(f.name)
            dest = target / f.name
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open('xb') as sink:
                shutil.copyfileobj(tar.extractfile(f), sink)
    pair.need(not expected, 'missing seed files')


def api(endpoint):
    cmd = ['gh','api',f'repos/{REPO}/actions/{endpoint}']
    for i in range(4):
        p = subprocess.run(cmd, capture_output=True)
        if p.returncode == 0:
            return json.loads(p.stdout)
        if b'HTTP 404' in p.stderr:
            return None  # Previous run has expired.
        time.sleep(5*(i+1))
    p.check_returncode()


def fetch(stage, key, folder, keys):
    from ci_cache import sha
    ident, expected = JOBS[stage]
    if key != expected or os.getenv('GITHUB_REPOSITORY') != REPO:
        return False
    job = api(f'jobs/{ident}')
    # Avoid a duplicate computation while the original workers are still busy.
    waited = job and job['status'] != 'completed'
    deadline = time.monotonic() + 315*60
    while job and job['status'] != 'completed':
        pair.need(time.monotonic() < deadline, 'original run not finished')
        print(f'Waiting for original {stage} job {ident}: '+job['status'],flush=True)
        time.sleep(90)
        job = api(f'jobs/{ident}')
    if not job or job['conclusion'] != 'success':
        pair.need(not waited, 'original job did not succeed, no cache will be published')
        return False
    pair.need((job['run_id'], job['head_sha'], job['name']) ==
              (RUN, HEAD, 'Rebuild '+stage), 'unexpected seed job')
    records = api(f'runs/{RUN}/artifacts')
    choices = [a for a in (records or {}).get('artifacts',[])
               if a['name']=='lean-'+stage and not a['expired']]
    if not choices:
        return False
    pair.need(len(choices)==1, 'ambiguous seed')
    a = choices[0]
    run = a['workflow_run']
    pair.need(run['id']==RUN and run['head_sha']==HEAD and
              run['head_repository_id']==run['repository_id'], 'wrong artifact origin')
    folder.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=folder.parent) as tmp:
        scratch = Path(tmp)
        archive = scratch / 'download.zip'
        with archive.open('wb') as out:
            subprocess.run(['gh','api',f"repos/{REPO}/actions/artifacts/{a['id']}/zip"],
                           check=True, stdout=out)
        pair.need('sha256:'+sha(archive)==a['digest'], 'wrong GitHub artifact SHA-256')
        compressed = scratch / (stage+'.tar.zst')
        with zipfile.ZipFile(archive) as data:
            pair.need(data.namelist()==[compressed.name], 'unexpected artifact contents')
            with data.open(compressed.name) as stream, compressed.open('wb') as out:
                shutil.copyfileobj(stream, out)
        archive.unlink()
        with subprocess.Popen(['zstd','-dcq', compressed], stdout=subprocess.PIPE) as proc:
            with proc.stdout as data:
                extract(data, stage, scratch, keys)
                while data.read(2**20):
                    pass
            pair.need(proc.wait()==0,'truncated seed')
        if folder.exists():
            shutil.rmtree(folder)
        (scratch/stage).rename(folder)
    print(f"Seeded {stage} from successful job {ident}, {a['digest']}",flush=True)
    return True
